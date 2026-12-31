/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
import TauCeti.Algebra.Module.Submodule.Pointwise

/-!
# The dual submodule of a sesquilinear form

Let `K` be a commutative ring with a ring endomorphism `σ`, let `R` be a commutative coefficient
ring with `[Algebra R K]` (typically a ring of integers inside its fraction field) whose image in
`K` is mapped into itself by `σ`, and let `B : V →ₛₗ[σ] V →ₗ[K] K` be a form, `σ`-semilinear in
its first argument and linear in its second. The **dual** of an `R`-submodule
`N` of `V` is

`N^∨ = {x ∈ V | B x y ∈ R for all y ∈ N}`.

The stability of `R` under `σ` is what makes `N^∨` an `R`-submodule: `B (r • x) y = σ r * B x y`.
For `σ = id` this is Mathlib's `LinearMap.BilinForm.dualSubmodule`
(`LinearMap.dualSubmodule_eq_bilinFormDualSubmodule`); for the conjugation of a quadratic
extension `E/F` and `R = 𝓞 E` it is the dual of a hermitian or skew-hermitian lattice.

Duals are compatible with adjoint maps: if `B' w (f v) = B (g w) v`, the dual of the image `f N` is
the preimage of `N^∨` under `g` (`LinearMap.dualSubmodule_map`). The main application is the
**duality of projection and intersection**: for a subspace `Z` with a complement `Q` orthogonal
to `Z`, for instance `Q = Z^⊥` when `V = Z ⊕ Z^⊥`, and the projection `P` onto `Z` along `Q`, the
dual of `P N` taken inside `Z` for the restricted form is `N^∨ ∩ Z`
(`LinearMap.dualSubmodule_map_projectionOnto`). Only the identity `B z (P y) = B z y` for
`z ∈ Z` enters (`LinearMap.apply_projection_of_le_orthogonalBilin`): `N` is an arbitrary
`R`-submodule, and neither a symmetry of `B`, nor its nondegeneracy, nor any finiteness is
assumed. Its case of the real inner product and `R = ℤ` is
`ZLattice.dual_map_orthogonalProjectionOnto`.

For an `ε`-hermitian form, `B y x = ε σ (B x y)` with `ε = ±1`, membership in the dual may be
tested with `x` in either argument (`LinearMap.mem_dualSubmodule_iff_flip`). If moreover `e`
spans `V` over a field `K` with `B e e ≠ 0`, the dual of the line `R e` is the line
`R (B e e)⁻¹ e` (`LinearMap.dualSubmodule_span_singleton`).

## Main definitions

* `LinearMap.dualSubmodule B hσ N`: the dual `{x | ∀ y ∈ N, B x y ∈ R}` of an `R`-submodule `N`.

## Main statements

* `LinearMap.dualSubmodule_anti`, `LinearMap.dualSubmodule_sup`: dualizing reverses inclusions
  and takes sums to intersections.
* `LinearMap.le_dualSubmodule_iff`: `N` lies in its dual exactly when `B` is `R`-valued on
  pairs of vectors of `N`.
* `LinearMap.smul_dualSubmodule_le_of_smul_le`: conjugate scales reverse direction under duality.
* `LinearMap.dualSubmodule_map`: the dual of an image under a map with an adjoint is the preimage
  of the dual under the adjoint.
* `LinearMap.dualSubmodule_smul`: the dual of `a N` is `a'⁻¹ N^∨` if `a'` is a unit and adjoint
  to `a`, for one form or two; `LinearMap.BilinForm.dualSubmodule_smul` is the case of bilinear
  forms.
* `LinearMap.apply_projection_of_le_orthogonalBilin`: `B z (P v) = B z v` for `z ∈ Z` and the
  projection `P` onto `Z` along a complement orthogonal to `Z`.
* `LinearMap.commute_projection_orthogonalBilin`: the orthogonal projection to a submodule that is
  stable under an operator and its adjoint commutes with the operator.
* `LinearMap.dualSubmodule_map_projectionOnto`: the dual of the projection of `N` to `Z` along a
  complement orthogonal to `Z` is `N^∨ ∩ Z`.
* `LinearMap.map_projectionOnto_le_dualSubmodule_comap_subtype`: the projection of an integral
  submodule lies in the dual of its intersection with `Z` when `B Q Z = 0`.
* `LinearMap.mem_dualSubmodule_span`: membership in the dual of a span is tested on the spanning
  set.
* `LinearMap.apply_mem_one_comm`: for an `ε`-hermitian form, `B v w ∈ R` if and only if
  `B w v ∈ R`.
* `LinearMap.mem_dualSubmodule_span_singleton`, `LinearMap.dualSubmodule_span_singleton`: the dual
  of a line, and the dual of a lattice of rank one.

## Provenance

`LinearMap.dualSubmodule_map_projectionOnto` is adapted from `New.Grading.formFin_stringProj` and
`New.Grading.mem_latticeMinus_iff_formFin` (file `src/Lib/Weil/Periods/PointLattice.lean`) in
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), which
prove it for a self-dual lattice over the finite adeles of a CM field and a coordinate projection
along the string of a grading, testing membership with the lattice vector in the first argument.
The dual submodule of a sesquilinear form, the statement for an arbitrary submodule, coefficient
ring and complement, and the general adjoint form `LinearMap.dualSubmodule_map` are new here.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, §82, for dual lattices.
* T. Horesh and Y. Karasik, *Equidistribution of primitive lattices in `ℝⁿ`*, Quart. J. Math. 74
  (2023), 1253–1294, Proposition B.5, for the duality of projection and intersection for lattices
  in a euclidean space.
-/

public section

open scoped Pointwise

namespace LinearMap

section Semiring

variable {R K V W : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K]
  [AddCommMonoid V] [Module K V] [Module R V] [IsScalarTower R K V]
  [AddCommMonoid W] [Module K W] [Module R W] [IsScalarTower R K W] {σ : K →+* K}
  (B : V →ₛₗ[σ] V →ₗ[K] K) (hσ : ∀ r : R, σ (algebraMap R K r) ∈ (1 : Submodule R K))

/-- The **dual submodule** of an `R`-submodule `N` for a form `B`, `σ`-semilinear in its first
argument: the vectors `x` with `B x y ∈ R` for every `y ∈ N`. The hypothesis `hσ`, that `σ` maps
the image of `R` into itself, makes it an `R`-submodule. -/
def dualSubmodule (N : Submodule R V) : Submodule R V where
  carrier := {x | ∀ y ∈ N, B x y ∈ (1 : Submodule R K)}
  add_mem' {a b} ha hb y hy := by
    rw [map_add, LinearMap.add_apply]
    exact add_mem (ha y hy) (hb y hy)
  zero_mem' y _ := by
    rw [map_zero, LinearMap.zero_apply]
    exact zero_mem _
  smul_mem' r x hx y hy := by
    rw [← algebraMap_smul K r x, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
    obtain ⟨a, ha⟩ := Submodule.mem_one.1 (hσ r)
    obtain ⟨b, hb⟩ := Submodule.mem_one.1 (hx y hy)
    exact Submodule.mem_one.2 ⟨a * b, by rw [map_mul, ha, hb]⟩

variable {B hσ} in
/-- A vector lies in the dual of `N` if and only if its products with the vectors of `N` lie in
`R`. -/
theorem mem_dualSubmodule {N : Submodule R V} {x : V} :
    x ∈ B.dualSubmodule hσ N ↔ ∀ y ∈ N, B x y ∈ (1 : Submodule R K) :=
  Iff.rfl

variable {B hσ} in
/-- Membership in the dual of the `R`-span of a set `s` is tested on `s`: a vector lies in the
dual of `span R s` if and only if its products with the members of `s` lie in `R`. -/
theorem mem_dualSubmodule_span {s : Set V} {x : V} :
    x ∈ B.dualSubmodule hσ (Submodule.span R s) ↔ ∀ y ∈ s, B x y ∈ (1 : Submodule R K) :=
  -- The vectors `y` with `B x y ∈ R` form the preimage of `R` under `B x`, an `R`-submodule.
  (Submodule.span_le (p := (1 : Submodule R K).comap ((B x).restrictScalars R)))

/-- Dualizing reverses inclusions. -/
theorem dualSubmodule_anti : Antitone (B.dualSubmodule hσ) :=
  fun _ _ h _ hx y hy ↦ hx y (h hy)

variable {B hσ} in
/-- A submodule lies in its own dual exactly when `B` takes values in `R` on pairs of its
vectors. -/
theorem le_dualSubmodule_iff {N : Submodule R V} :
    N ≤ B.dualSubmodule hσ N ↔ ∀ x ∈ N, ∀ y ∈ N, B x y ∈ (1 : Submodule R K) :=
  Iff.rfl

/-- Every vector lies in the dual of the zero submodule. -/
@[simp]
theorem dualSubmodule_bot : B.dualSubmodule hσ ⊥ = ⊤ :=
  eq_top_iff.2 fun x _ y hy ↦ by
    rw [(Submodule.mem_bot R).1 hy, map_zero]
    exact zero_mem _

/-- The dual of a sum of submodules is the intersection of their duals. -/
@[simp]
theorem dualSubmodule_sup (N₁ N₂ : Submodule R V) :
    B.dualSubmodule hσ (N₁ ⊔ N₂) = B.dualSubmodule hσ N₁ ⊓ B.dualSubmodule hσ N₂ := by
  refine le_antisymm (le_inf (B.dualSubmodule_anti hσ le_sup_left)
    (B.dualSubmodule_anti hσ le_sup_right)) fun x hx y hy ↦ ?_
  obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
  rw [map_add]
  exact add_mem (mem_dualSubmodule.1 hx₁ y₁ hy₁) (mem_dualSubmodule.1 hx₂ y₂ hy₂)

/-- **Duals of images.** Let `B` and `B'` be forms on `V` and `W`, and `f : V → W`, `g : W → V`
`R`-linear maps adjoint to each other, `B' w (f v) = B (g w) v`. The dual of the image `f N` is
the preimage of the dual `N^∨` under `g`. -/
theorem dualSubmodule_map (B' : W →ₛₗ[σ] W →ₗ[K] K) {f : V →ₗ[R] W} {g : W →ₗ[R] V}
    (hfg : ∀ w v, B' w (f v) = B (g w) v) (N : Submodule R V) :
    B'.dualSubmodule hσ (N.map f) = (B.dualSubmodule hσ N).comap g := by
  ext w
  simp only [mem_dualSubmodule, Submodule.mem_comap, Submodule.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, hfg]

/-- **Duals of scaled submodules.** Let `a` be an element of a monoid acting on `V` and `a'` a unit
of another one, such that `B' v (a • w) = B (a' • v) w`. The dual of `a • N` for `B'` is `a'⁻¹`
times the dual of `N` for `B`. For `B' = B` the hypothesis says that `a` and `a'` are adjoint to
each other. The monoids can differ, as for left and right multiplication on an algebra. -/
theorem dualSubmodule_smul {A A' : Type*} [Monoid A] [DistribMulAction A V] [SMulCommClass A R V]
    [Monoid A'] [DistribMulAction A' V] [SMulCommClass A' R V] {B B' : V →ₛₗ[σ] V →ₗ[K] K}
    {a : A} {a' : A'ˣ} (h : ∀ v w, B' v (a • w) = B (a' • v) w) (N : Submodule R V) :
    B'.dualSubmodule hσ (a • N) = a'⁻¹ • B.dualSubmodule hσ N := by
  rw [Submodule.pointwise_smul_def,
    dualSubmodule_map B hσ B' (g := DistribSMul.toLinearMap R V (a' : A'))
      (fun v w ↦ by simpa only [DistribSMul.toLinearMap_apply, Units.smul_def] using h v w) N]
  ext v
  -- Units act on submodules through the monoid `A'`. By definition this is the pointwise action of
  -- the group `A'ˣ`, to which the lemma applies.
  refine .trans ?_ (Submodule.mem_pointwise_smul_iff_inv_smul_mem (g := a'⁻¹)).symm
  rw [inv_inv, Units.smul_def, Submodule.mem_comap, DistribSMul.toLinearMap_apply]

/-- Conjugate scales reverse direction under duality: a lower bound `σ(c) • L ≤ M`
induces the upper bound `c • Mᵛ ≤ Lᵛ`. The scalar need not be invertible. -/
theorem smul_dualSubmodule_le_of_smul_le (c : K) {L M : Submodule R V} (h : σ c • L ≤ M) :
    c • B.dualSubmodule hσ M ≤ B.dualSubmodule hσ L := by
  have hscale : B.dualSubmodule hσ (σ c • L) =
      (B.dualSubmodule hσ L).comap (DistribSMul.toLinearMap R V c) := by
    rw [Submodule.pointwise_smul_def]
    exact B.dualSubmodule_map hσ B (fun x y ↦ by simp [map_smulₛₗ]) L
  rw [Submodule.pointwise_smul_def, Submodule.map_le_iff_le_comap, ← hscale]
  exact B.dualSubmodule_anti hσ h

end Semiring

section Ring

/-- If `B z q = 0` for all `z ∈ Z` and `q ∈ Q`, projecting the second argument along `Q` does
not change its pairing with any `z ∈ Z`. -/
theorem apply_projection_of_le_orthogonalBilin {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] {σ τ : K →+* K} (B : V →ₛₗ[σ] V →ₛₗ[τ] K)
    {Z Q : Submodule K V} (h : IsCompl Z Q) (hQ : Q ≤ Z.orthogonalBilin B)
    {z : V} (hz : z ∈ Z) (v : V) : B z (Z.projection Q h v) = B z v := by
  have hv := Submodule.mem_orthogonalBilin.1 (hQ (Submodule.sub_projection_mem h v)) z hz
  exact (sub_eq_zero.mp (by simpa only [map_sub] using hv)).symm

/-- Let `T'` be adjoint to `T` for the form `B`, and let the submodule `X` be complemented by its
orthogonal for `B`. If `T` and `T'` preserve `X`, the orthogonal projection to `X` commutes with
`T`. -/
theorem commute_projection_orthogonalBilin {R K V P : Type*} [CommSemiring R] [CommRing K]
    [AddCommGroup V] [Module K V] [AddCommMonoid P] [Module R P] {σ τ : K →+* R}
    {B : V →ₛₗ[σ] V →ₛₗ[τ] P} {X : Submodule K V} (hX : IsCompl X (X.orthogonalBilin B))
    {T T' : Module.End K V} (h : ∀ v w, B (T' v) w = B v (T w)) (hT : ∀ x ∈ X, T x ∈ X)
    (hT' : ∀ x ∈ X, T' x ∈ X) : Commute (X.projection _ hX) T := by
  rw [LinearMap.IsIdempotentElem.commute_iff (Submodule.isIdempotentElem_projection _),
    Submodule.range_projection, Submodule.ker_projection, Module.End.mem_invtSubmodule,
    Module.End.mem_invtSubmodule]
  exact ⟨hT, fun y hy ↦ Submodule.mem_orthogonalBilin.2 fun x hx ↦
    (h x y).symm.trans (Submodule.mem_orthogonalBilin.1 hy _ (hT' x hx))⟩

variable {R K V : Type*} [CommSemiring R] [CommRing K] [Algebra R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V] {σ : K →+* K}
  (B : V →ₛₗ[σ] V →ₗ[K] K) (hσ : ∀ r : R, σ (algebraMap R K r) ∈ (1 : Submodule R K))

/-- **Duality of projection and intersection.** Let `Z` be a subspace of `V` with a complement
`Q` orthogonal to it (`B z q = 0` for `z ∈ Z`, `q ∈ Q`), for instance `Q = Z^⊥` when
`V = Z ⊕ Z^⊥`, and let `P` be the projection onto `Z` along `Q`. For every `R`-submodule `N`,
the dual of `P N` taken inside `Z` for the restricted form is `N^∨ ∩ Z`. -/
theorem dualSubmodule_map_projectionOnto {Z Q : Submodule K V} (h : IsCompl Z Q)
    (hQ : Q ≤ Z.orthogonalBilin B) (N : Submodule R V) :
    (B.domRestrict₁₂ Z Z).dualSubmodule hσ (N.map ((Z.projectionOnto Q h).restrictScalars R)) =
      (B.dualSubmodule hσ N).comap (Z.subtype.restrictScalars R) :=
  dualSubmodule_map B hσ _ (fun z v ↦ by
    simp [domRestrict₁₂_apply, apply_projection_of_le_orthogonalBilin B h hQ z.property]) N

/-- **Duality of projection and intersection** for the orthogonal decomposition
`V = Z ⊕ Z^⊥`: for the projection `P` onto `Z` along `Z^⊥` and every `R`-submodule `N`, the dual
of `P N` taken inside `Z` is `N^∨ ∩ Z`. -/
theorem dualSubmodule_map_projectionOnto_orthogonalBilin {Z : Submodule K V}
    (h : IsCompl Z (Z.orthogonalBilin B)) (N : Submodule R V) :
    (B.domRestrict₁₂ Z Z).dualSubmodule hσ (N.map ((Z.projectionOnto _ h).restrictScalars R)) =
      (B.dualSubmodule hσ N).comap (Z.subtype.restrictScalars R) :=
  dualSubmodule_map_projectionOnto B hσ h le_rfl N

/-- For an integral submodule `M`, the projection to `Z` is contained in the dual of the
intersection with `Z`, provided `B q z = 0` for `q ∈ Q` and `z ∈ Z`, with the complementary
summand `Q` in the first argument. This bound does not require lattice biduality. -/
theorem map_projectionOnto_le_dualSubmodule_comap_subtype {Z Q : Submodule K V}
    (h : IsCompl Z Q) (hQ : Z ≤ Q.orthogonalBilin B)
    {M : Submodule R V} (hM : M ≤ B.dualSubmodule hσ M) :
    M.map ((Z.projectionOnto Q h).restrictScalars R) ≤
      (B.domRestrict₁₂ Z Z).dualSubmodule hσ (M.comap (Z.subtype.restrictScalars R)) := by
  let i := Z.subtype.restrictScalars R
  let p := (Z.projectionOnto Q h).restrictScalars R
  have hadj (v : V) (z : Z) : B v (i z) = (B.domRestrict₁₂ Z Z) (p v) z := by
    have hQ' : Q ≤ Z.orthogonalBilin B.flip :=
      (Submodule.le_orthogonalBilin_flip_iff_le_orthogonalBilin (B := B)).2 hQ
    simpa only [i, p, restrictScalars_apply, Submodule.coe_subtype, domRestrict₁₂_apply,
      Submodule.coe_projectionOnto_apply, flip_apply] using
      (B.flip.apply_projection_of_le_orthogonalBilin h hQ' z.property v).symm
  rw [Submodule.map_le_iff_le_comap,
    ← dualSubmodule_map (B.domRestrict₁₂ Z Z) hσ B hadj]
  exact hM.trans (B.dualSubmodule_anti hσ (Submodule.map_comap_le i M))

end Ring

section SignedHermitian

variable {R K V : Type*} [CommRing R] [CommRing K] [Algebra R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V] {σ : K →+* K}
  {B : V →ₛₗ[σ] V →ₗ[K] K} {hσ : ∀ r : R, σ (algebraMap R K r) ∈ (1 : Submodule R K)}

variable (hσ) in
include hσ in
omit [Module R V] [IsScalarTower R K V] in
/-- For an `ε`-hermitian form, `B w v = ε σ (B v w)` with `ε = ±1`, the values `B w v` and `B v w`
lie in `R` together, since `σ` maps `R` into itself. -/
theorem apply_mem_one_comm {ε : ℤˣ} (hB : ∀ v w, B w v = ε • σ (B v w)) {v w : V} :
    B v w ∈ (1 : Submodule R K) ↔ B w v ∈ (1 : Submodule R K) := by
  have key (c : K) (hc : c ∈ (1 : Submodule R K)) : ε • σ c ∈ (1 : Submodule R K) := by
    obtain ⟨a, rfl⟩ := Submodule.mem_one.1 hc
    rw [Units.smul_def]
    exact Submodule.smul_of_tower_mem _ _ (hσ a)
  exact ⟨fun h ↦ hB v w ▸ key _ h, fun h ↦ hB w v ▸ key _ h⟩

/-- For an `ε`-hermitian form, `B w v = ε σ (B v w)` with `ε = ±1`, membership in the dual can
be tested with the vector in the second argument: `x ∈ N^∨` if and only if `B y x ∈ R` for every
`y ∈ N`. -/
theorem mem_dualSubmodule_iff_flip {ε : ℤˣ} (hB : ∀ v w, B w v = ε • σ (B v w))
    {N : Submodule R V} {x : V} :
    x ∈ B.dualSubmodule hσ N ↔ ∀ y ∈ N, B y x ∈ (1 : Submodule R K) :=
  mem_dualSubmodule.trans (forall₂_congr fun _ _ ↦ apply_mem_one_comm hσ hB)

end SignedHermitian

section SpanSingleton

variable {R K V : Type*} [CommSemiring R] [CommRing K] [Algebra R K]
  [AddCommMonoid V] [Module K V] [Module R V] [IsScalarTower R K V] {σ : K →+* K}
  {B : V →ₛₗ[σ] V →ₗ[K] K} {hσ : ∀ r : R, σ (algebraMap R K r) ∈ (1 : Submodule R K)}

/-- A vector lies in the dual of the `R`-line through `e` if and only if its product with `e`
lies in `R`. -/
theorem mem_dualSubmodule_span_singleton {e x : V} :
    x ∈ B.dualSubmodule hσ (R ∙ e) ↔ B x e ∈ (1 : Submodule R K) :=
  mem_dualSubmodule_span.trans Set.forall_mem_singleton

end SpanSingleton

section RankOne

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V] {σ : K →+* K}
  {B : V →ₛₗ[σ] V →ₗ[K] K} {hσ : ∀ r : R, σ (algebraMap R K r) ∈ (1 : Submodule R K)}

/-- **The dual of a lattice of rank one.** Let `B` be an `ε`-hermitian form and `e` a vector
spanning `V` over `K` with `B e e ≠ 0`. The dual of the `R`-line through `e` is the `R`-line
through `(B e e)⁻¹ • e`. For `B e e = ϖ ^ a` with `ϖ` a uniformizer, this is the line through
`ϖ ^ (-a) • e`. -/
theorem dualSubmodule_span_singleton {ε : ℤˣ} (hB : ∀ v w, B w v = ε • σ (B v w)) {e : V}
    (he : K ∙ e = ⊤) (hee : B e e ≠ 0) :
    B.dualSubmodule hσ (R ∙ e) = R ∙ (B e e)⁻¹ • e := by
  have hflip (v w : V) : B v w ∈ (1 : Submodule R K) → B w v ∈ (1 : Submodule R K) :=
    (apply_mem_one_comm hσ hB).1
  ext x
  rw [mem_dualSubmodule_span_singleton, Submodule.mem_span_singleton]
  constructor
  · intro h
    obtain ⟨c, rfl⟩ := (Submodule.span_singleton_eq_top_iff K e).1 he x
    obtain ⟨r, hr⟩ := Submodule.mem_one.1 (hflip _ _ h)
    refine ⟨r, ?_⟩
    rw [map_smul, smul_eq_mul] at hr
    rw [← algebraMap_smul K, hr, smul_smul, mul_assoc, mul_inv_cancel₀ hee, mul_one]
  · rintro ⟨r, rfl⟩
    refine hflip _ _ (Submodule.mem_one.2 ⟨r, ?_⟩)
    rw [← algebraMap_smul K r, smul_smul, map_smul, smul_eq_mul, mul_assoc,
      inv_mul_cancel₀ hee, mul_one]

end RankOne

section BilinForm

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]

/-- For `σ = id` the dual submodule is Mathlib's `LinearMap.BilinForm.dualSubmodule`. -/
theorem dualSubmodule_eq_bilinFormDualSubmodule (B : LinearMap.BilinForm K V)
    (hσ : ∀ r : R, RingHom.id K (algebraMap R K r) ∈ (1 : Submodule R K)) (N : Submodule R V) :
    LinearMap.dualSubmodule B hσ N = B.dualSubmodule N :=
  Submodule.ext fun _ ↦ mem_dualSubmodule.trans (BilinForm.mem_dualSubmodule B).symm

/-- **Duals of scaled submodules**, for bilinear forms: the case `σ = id` of
`LinearMap.dualSubmodule_smul`. If `B' v (a • w) = B (a' • v) w` and `a'` is a unit, the dual of
`a • N` for `B'` is `a'⁻¹` times the dual of `N` for `B`. -/
theorem BilinForm.dualSubmodule_smul {A A' : Type*} [Monoid A] [DistribMulAction A V]
    [SMulCommClass A R V] [Monoid A'] [DistribMulAction A' V] [SMulCommClass A' R V]
    {B B' : LinearMap.BilinForm K V} {a : A} {a' : A'ˣ} (h : ∀ v w, B' v (a • w) = B (a' • v) w)
    (N : Submodule R V) : B'.dualSubmodule (a • N) = a'⁻¹ • B.dualSubmodule N := by
  have hσ (r : R) : RingHom.id K (algebraMap R K r) ∈ (1 : Submodule R K) :=
    Submodule.mem_one.2 ⟨r, rfl⟩
  simpa only [dualSubmodule_eq_bilinFormDualSubmodule] using LinearMap.dualSubmodule_smul hσ h N

end BilinForm

end LinearMap
