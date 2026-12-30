/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan, Zayn Blore
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Projectivization.Subspace

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Normalized representatives of projective points

A projective point represented by a tuple can be normalized at any nonzero coordinate.
The resulting representative has that coordinate equal to `1`, and its other coordinates
are the corresponding left ratios `(x i)⁻¹ * x j`, that is the ratios `x j / x i` over a field
(`Projectivization.exists_rep_apply_eq_one_of_ne_zero`). These ratios do not depend on the
representative (`TauCeti.projectivization_inv_rep_mul_rep_mk`, and
`Projectivization.rep_div_rep_mk` over a field), nor do the ratios of two linear forms over a field
(`Projectivization.map_rep_div_map_rep_mk`). This gives affine coordinates without a
finiteness assumption on the index type.

Two nonzero vectors give the same point exactly when the first lies on the line spanned by the
second (`Projectivization.mk_eq_mk_iff_mem_span`), and equal nonzero vectors give the same point
whatever the proofs that they are nonzero (`Projectivization.mk_eq_mk_of_eq`).

A linear map `G : V →ₗ[K] W` induces the map `Projectivization.linearProjection G`, sending
`[v]` to `[G v]` on the set `Projectivization.linearProjectionDomain G` of points where `G` does
not vanish (`Projectivization.linearProjection_mk`); for injective `G` it is the map
`Projectivization.map G` (`Projectivization.linearProjection_eq_map`).

For a linear form `f`, the representative `(f x.rep)⁻¹ • x.rep` of a point `x`
(`Projectivization.normalizedRep f x`) is, where `f` does not vanish at `x`, the unique vector of
the line `x` on which `f` takes the value `1` (`Projectivization.apply_normalizedRep`,
`Projectivization.eq_normalizedRep_of_mem_submodule`); in homogeneous coordinates it is
`(f v)⁻¹ • v` (`Projectivization.normalizedRep_mk`), and it vanishes exactly where `f` does
(`Projectivization.normalizedRep_eq_zero_iff`). For `V = K^{n+1}` and `f` a coordinate form this
is the representative of the standard affine chart whose coordinate is `1`.

The projectivization of a vector space has at most one point exactly when the space has dimension
at most one, as for `Projectivization K (Fin 1 → K)`
(`TauCeti.projectivization_subsingleton_iff_rank_le_one`), and two nonzero vectors of a subspace of
dimension at most one give the same point (`Projectivization.mk_eq_mk_of_mem_of_rank_le_one`).
In particular a linear map on `K²` which is not injective sends all vectors at which it does not
vanish to the same point (`Projectivization.mk_eq_mk_of_not_injective`). So a nonzero singular
`2 × 2` matrix has rank one: it kills exactly the vectors of one line and sends every other vector
into a single line (`Projectivization.exists_mk_eq_and_mk_mulVec_eq_of_det_eq_zero`).

The file also records `Projectivization.submodule_map`: the line of the image of a projective point
under an injective semilinear map is the image of its line. So the image of the induced map consists
of the points whose lines lie in the range (`Projectivization.mem_range_map_iff`), that is, it is
the projectivization of the range (`Projectivization.range_map`), and two injective
semilinear maps induce maps with the same image exactly when they have the same range
(`Projectivization.range_map_eq_range_map_iff`), and the induced map is surjective exactly when the
semilinear map is (`Projectivization.surjective_map_iff`). The line of a nonzero vector lies in a
submodule
exactly when the vector does (`Projectivization.submodule_mk_le_iff`). A semilinear equivalence
induces a bijection of projective spaces (`LinearEquiv.mapProjectivization`), and so does a
bijective semilinear map (`Projectivization.map_bijective`). A vector lies on the line of a point
exactly when it is zero or spans that point (`Projectivization.mem_submodule_iff`). Rescaling an
injective semilinear map by a nonzero scalar does not change the map it induces on projective spaces
(`Projectivization.map_smul_eq_map`), and a point lies in the projectivization of a submodule
exactly when its representative lies in the submodule
(`Submodule.mem_projectivization_iff_rep_mem`).
Over a field, `Projectivization.mk_eq_mk_iff_forall_mul_eq` characterizes equality of projective
points by vanishing of all their `2 × 2` homogeneous minors; on the projective line this is the
vanishing of a single determinant (`Projectivization.mk_eq_mk_iff_det_eq_zero`). In column
coordinates, the points `[1 : x]` and `[1 : y]` coincide exactly when `x = y`
(`Projectivization.mk_one_eq_mk_one_iff`), none of them is `[0 : 1]`
(`Projectivization.mk_one_ne_mk_zero_one`), and every other point is one of them
(`Projectivization.exists_eq_mk_one_of_ne`).

The normalization lemmas are adapted from Ralf Stephan's `ArithmeticHeights/Northcott.lean` in
[`rwst/Subspace-Theorems`](https://github.com/rwst/Subspace-Theorems/blob/e443c2479e19f7665b31d8e94e2317c8ced1ca06/ArithmeticHeights/Northcott.lean),
commit `e443c2479e19f7665b31d8e94e2317c8ced1ca06` (Apache 2.0).
-/

public section

namespace Projectivization

section DivisionRing

variable (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The equivalence with one-dimensional subspaces retains the underlying line. -/
@[simp]
theorem coe_equivSubmodule (p : Projectivization K V) :
    (equivSubmodule K V p).val = p.submodule :=
  -- Mathlib has no equivSubmodule_apply lemma; its forward map is definitionally submodule.
  (rfl)

variable {K} in
/-- Two nonzero vectors give the same projective point exactly when the first lies on the line
spanned by the second. -/
theorem mk_eq_mk_iff_mem_span {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    mk K v hv = mk K w hw ↔ v ∈ K ∙ w := by
  rw [mk_eq_mk_iff', Submodule.mem_span_singleton]

variable {K} in
/-- Equal nonzero vectors span the same projective point, whatever the nonvanishing proofs. -/
theorem mk_eq_mk_of_eq {v w : V} (h : v = w) {hv : v ≠ 0} {hw : w ≠ 0} :
    mk K v hv = mk K w hw := by
  subst h
  rfl

variable {K} in
/-- The projectivization of a vector space has at most one point exactly when the space has
dimension at most one: all nonzero vectors of a line span the same line, and if all nonzero vectors
span the same line, then any one of them spans the space. -/
@[simp]
theorem _root_.TauCeti.projectivization_subsingleton_iff_rank_le_one :
    Subsingleton (Projectivization K V) ↔ Module.rank K V ≤ 1 := by
  refine ⟨fun _ ↦ rank_le_one_iff.2 ?_, fun h ↦ ?_⟩
  · rcases subsingleton_or_nontrivial V with hV | hV
    · exact ⟨0, fun v ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    refine ⟨v₀, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · exact ⟨0, by rw [hv, zero_smul]⟩
    exact (mk_eq_mk_iff' K _ _ hv hv₀).1 (Subsingleton.elim _ _)
  have : FiniteDimensional K V := Module.rank_lt_aleph0_iff.1 (h.trans_lt Cardinal.one_lt_aleph0)
  have htop (p : Projectivization K V) : p.submodule = ⊤ :=
    Submodule.eq_of_le_of_finrank_le le_top <| by
      rw [finrank_top, p.finrank_submodule]
      exact Module.finrank_le_of_rank_le (by exact_mod_cast h)
  exact ⟨fun x y ↦ submodule_injective ((htop x).trans (htop y).symm)⟩

variable {K} in
/-- Two nonzero vectors of a subspace of dimension at most one give the same projective point. -/
theorem mk_eq_mk_of_mem_of_rank_le_one {S : Submodule K V} (hS : Module.rank K S ≤ 1) {v w : V}
    (hv : v ∈ S) (hw : w ∈ S) (hv0 : v ≠ 0) (hw0 : w ≠ 0) : mk K v hv0 = mk K w hw0 := by
  have := TauCeti.projectivization_subsingleton_iff_rank_le_one.2 hS
  have h := Subsingleton.elim (mk K (⟨v, hv⟩ : S) (by simpa using hv0))
    (mk K (⟨w, hw⟩ : S) (by simpa using hw0))
  simpa [map_mk] using congrArg (map S.subtype S.injective_subtype) h

variable {K} in
/-- **A non-injective linear map on `K²` has a single projective value.** If `A : K² → V` is not
injective, its range has dimension at most one, so any two vectors at which `A` does not vanish
are sent to the same point of `ℙ(V)`. -/
theorem mk_eq_mk_of_not_injective {A : (Fin 2 → K) →ₗ[K] V} (hA : ¬Function.Injective A)
    {t t' : Fin 2 → K} (ht : A t ≠ 0) (ht' : A t' ≠ 0) : mk K (A t) ht = mk K (A t') ht' := by
  -- By rank-nullity, the nonzero kernel leaves the range of dimension at most one.
  have h := LinearMap.finrank_range_add_finrank_ker A
  have hker : 0 < Module.finrank K (LinearMap.ker A) :=
    Nat.pos_of_ne_zero fun h ↦ hA (LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 h))
  rw [Module.finrank_fin_fun] at h
  refine mk_eq_mk_of_mem_of_rank_le_one (S := LinearMap.range A) ?_
    (LinearMap.mem_range_self A t) (LinearMap.mem_range_self A t') ht ht'
  rw [← Module.finrank_eq_rank]
  exact_mod_cast (by omega : Module.finrank K (LinearMap.range A) ≤ 1)

variable {K} in
/-- The line of a nonzero vector `v` lies in a submodule exactly when `v` does. -/
theorem submodule_mk_le_iff {v : V} (hv : v ≠ 0) {S : Submodule K V} :
    (mk K v hv).submodule ≤ S ↔ v ∈ S := by
  rw [submodule_mk, Submodule.span_singleton_le_iff_mem]

end DivisionRing

open scoped Matrix in
/-- A nonzero `2 × 2` matrix `B` of determinant zero has rank one: there are lines `a` and `b`
such that `B` kills exactly the vectors of `a`, and sends every other vector into `b`. -/
theorem exists_mk_eq_and_mk_mulVec_eq_of_det_eq_zero {K : Type*} [Field K]
    {B : Matrix (Fin 2) (Fin 2) K} (hB : B ≠ 0) (hdet : B.det = 0) :
    ∃ a b : Projectivization K (Fin 2 → K), (∀ w (hw : w ≠ 0), B *ᵥ w = 0 ↔ mk K w hw = a) ∧
      ∀ w (hw : B *ᵥ w ≠ 0), mk K (B *ᵥ w) hw = b := by
  obtain ⟨v, hv, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, B *ᵥ w₀ ≠ 0 := by
    by_contra! h
    exact hB (Matrix.ext fun i j ↦ by simpa using congrFun (h (Pi.single j 1)) i)
  -- Rank-nullity: the kernel and the range of `B` are both lines.
  have hrank := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hker : 0 < Module.finrank K (LinearMap.ker B.mulVecLin) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, hBv⟩, fun h ↦ hv (congrArg Subtype.val h)⟩
  have hrange : 0 < Module.finrank K (LinearMap.range B.mulVecLin) :=
    Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨B *ᵥ w₀, LinearMap.mem_range.2 ⟨w₀, rfl⟩⟩, fun h ↦ hw₀ (congrArg Subtype.val h)⟩
  rw [Module.finrank_fin_fun] at hrank
  have hle : ∀ S : Submodule K (Fin 2 → K), Module.finrank K S ≤ 1 → Module.rank K S ≤ 1 :=
    fun S h ↦ by
      rw [← Module.finrank_eq_rank]
      exact_mod_cast h
  refine ⟨mk K v hv, mk K (B *ᵥ w₀) hw₀, fun w hw ↦ ⟨fun hBw ↦ mk_eq_mk_of_mem_of_rank_le_one
      (S := LinearMap.ker B.mulVecLin) (hle _ (by omega)) hBw hBv hw hv, fun h ↦ ?_⟩,
    fun w hw ↦ mk_eq_mk_of_mem_of_rank_le_one
      (S := LinearMap.range B.mulVecLin) (hle _ (by omega)) (LinearMap.mem_range.2 ⟨w, rfl⟩)
      (LinearMap.mem_range.2 ⟨w₀, rfl⟩) hw hw₀⟩
  obtain ⟨c, rfl⟩ := (mk_eq_mk_iff' K _ _ hw hv).1 h
  rw [Matrix.mulVec_smul, hBv, smul_zero]

section LinearProjection

variable {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W]

/-- The points `[v]` of `ℙ K V` with `G v ≠ 0`, for a linear map `G : V →ₗ[K] W`: the complement
of the projectivized kernel of `G`, on which `G` induces the map
`Projectivization.linearProjection G`. -/
def linearProjectionDomain (G : V →ₗ[K] W) : Set (Projectivization K V) :=
  ((LinearMap.ker G).projectivization : Set (Projectivization K V))ᶜ

/-- The point `[v]` lies in the domain of `Projectivization.linearProjection G` iff `G v ≠ 0`. -/
@[simp]
theorem mk_mem_linearProjectionDomain_iff (G : V →ₗ[K] W) {v : V} (hv : v ≠ 0) :
    mk K v hv ∈ linearProjectionDomain G ↔ G v ≠ 0 := by
  simp [linearProjectionDomain, LinearMap.mem_ker]

/-- A point lies in the domain of `Projectivization.linearProjection G` iff `G` does not vanish
on its representative. -/
theorem mem_linearProjectionDomain_iff (G : V →ₗ[K] W) {y : Projectivization K V} :
    y ∈ linearProjectionDomain G ↔ G y.rep ≠ 0 := by
  simpa only [mk_rep] using mk_mem_linearProjectionDomain_iff G y.rep_ne_zero

/-- The map `[v] ↦ [G v]` of projective spaces induced by a linear map `G`, on the set
`Projectivization.linearProjectionDomain G` of points where `G` does not vanish; it sends the
projectivized kernel of `G` to an arbitrary point. For surjective `G` it is the projection from
the projectivized kernel. -/
noncomputable def linearProjection [Nonempty (Projectivization K W)] (G : V →ₗ[K] W) :
    Projectivization K V → Projectivization K W :=
  open Classical in fun y ↦ if h : G y.rep = 0 then Classical.arbitrary _ else mk K (G y.rep) h

/-- The map induced by a linear map `G` in homogeneous coordinates, where `G` does not vanish. -/
@[simp]
theorem linearProjection_mk [Nonempty (Projectivization K W)] (G : V →ₗ[K] W) {v : V}
    (hv : v ≠ 0) (h : G v ≠ 0) : linearProjection G (mk K v hv) = mk K (G v) h := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K v hv
  have h' : G (mk K v hv).rep ≠ 0 := by simpa [← ha, Units.smul_def] using h
  simp only [linearProjection, h', ↓reduceDIte]
  exact (mk_eq_mk_iff K _ _ _ _).2 ⟨a, by simp [← ha, Units.smul_def]⟩

/-- For an injective linear map `G`, which vanishes nowhere off `0`, the map
`Projectivization.linearProjection G` is the map `Projectivization.map G` induced by `G`. -/
theorem linearProjection_eq_map [Nonempty (Projectivization K W)] (G : V →ₗ[K] W)
    (hG : Function.Injective G) : linearProjection G = map G hG := by
  funext x
  induction x using ind with
  | h v hv => rw [linearProjection_mk G hv ((map_ne_zero_iff G hG).2 hv), map_mk]

end LinearProjection

section Normalization

variable {K : Type*} [DivisionRing K] {ι : Type*}

/-- At any nonzero coordinate of a projective point, there is a representative normalized
to `1`, whose coordinates are the left ratios `(x.rep i)⁻¹ * x.rep j` of the chosen
representative's coordinates. Over a field these are the ratios `x.rep j / x.rep i`. -/
lemma exists_rep_apply_eq_one_of_ne_zero (x : Projectivization K (ι → K)) {i : ι}
    (hi : x.rep i ≠ 0) :
    ∃ (v : ι → K) (hv : v ≠ 0), v i = 1 ∧ (∀ j, v j = (x.rep i)⁻¹ * x.rep j) ∧
      mk K v hv = x := by
  refine ⟨(x.rep i)⁻¹ • x.rep, smul_ne_zero (inv_ne_zero hi) x.rep_ne_zero,
    by simpa only [Pi.smul_apply, smul_eq_mul] using inv_mul_cancel₀ hi,
    fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul], ?_⟩
  conv_rhs => rw [← x.mk_rep]
  exact (mk_eq_mk_iff' K _ _ _ x.rep_ne_zero).mpr ⟨_, rfl⟩

/-- Every projective point has a representative with some coordinate equal to `1`,
and its coordinates are the left ratios at that coordinate. -/
lemma exists_rep_apply_eq_one (x : Projectivization K (ι → K)) :
    ∃ (v : ι → K) (hv : v ≠ 0) (i : ι), v i = 1 ∧ (∀ j, v j = (x.rep i)⁻¹ * x.rep j) ∧
      mk K v hv = x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp x.rep_ne_zero
  obtain ⟨v, hv, h1, hratio, hmk⟩ := exists_rep_apply_eq_one_of_ne_zero x hi
  exact ⟨v, hv, i, h1, hratio, hmk⟩

/-- The left ratio `(v i)⁻¹ * v j` of two coordinates does not depend on the representative: for
the chosen representative of `[v]` it is the left ratio of the same coordinates of `v`, including
the value `0` when `v i` vanishes. Over a field this is the ratio `v j / v i`. -/
@[simp]
theorem _root_.TauCeti.projectivization_inv_rep_mul_rep_mk (v : ι → K) (hv : v ≠ 0) (i j : ι) :
    ((mk K v hv).rep i)⁻¹ * (mk K v hv).rep j = (v i)⁻¹ * v j := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K v hv
  simp [← ha, Units.smul_def, mul_inv_rev, mul_assoc]

end Normalization

variable {K : Type*} [Field K] {ι : Type*}

/-- Over a field, the ratio `v j / v i` of two coordinates does not depend on the representative:
for the chosen representative of `[v]` it is the ratio of the same coordinates of `v`, including
the value `0` when `v i` vanishes. Over a division ring only the left ratio is invariant
(`TauCeti.projectivization_inv_rep_mul_rep_mk`). -/
@[simp]
theorem rep_div_rep_mk (v : ι → K) (hv : v ≠ 0) (i j : ι) :
    (mk K v hv).rep j / (mk K v hv).rep i = v j / v i := by
  simp only [div_eq_inv_mul, TauCeti.projectivization_inv_rep_mul_rep_mk]

/-- The ratio `φ v / γ v` of two linear forms at a point `[v]`, computed on the chosen
representative, does not depend on the representative: both forms scale by the same factor. -/
@[simp]
theorem map_rep_div_map_rep_mk {V : Type*} [AddCommGroup V] [Module K V] (φ γ : V →ₗ[K] K)
    {v : V} (hv : v ≠ 0) : φ (mk K v hv).rep / γ (mk K v hv).rep = φ v / γ v := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K v hv
  rw [← ha, Units.smul_def, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ a.ne_zero]

/-- Two nonzero coordinate vectors over a field span the same line if and only if all their
`2 × 2` homogeneous minors vanish. -/
theorem mk_eq_mk_iff_forall_mul_eq {x y : ι → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    mk K x hx = mk K y hy ↔ ∀ i j : ι, x i * y j = x j * y i := by
  rw [mk_eq_mk_iff']
  constructor
  · rintro ⟨c, rfl⟩ i j
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, mul_comm (y i), ← mul_assoc]
  · intro h
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hy
    refine ⟨x j₀ / y j₀, funext fun i ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hj₀]
    exact (h i j₀).symm

/-- Two nonzero vectors of `K²` span the same line if and only if the `2 × 2` matrix with rows
these vectors has determinant zero. -/
theorem mk_eq_mk_iff_det_eq_zero {x y : Fin 2 → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    mk K x hx = mk K y hy ↔ (Matrix.of ![x, y]).det = 0 := by
  rw [mk_eq_mk_iff_forall_mul_eq, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_zero]
  refine ⟨fun h ↦ h 0 1, fun h i j ↦ ?_⟩
  fin_cases i <;> fin_cases j
  exacts [rfl, h, h.symm, rfl]

/-- The point `[1 : x]` of the projective line is never the point `[0 : 1]`. -/
@[simp]
theorem mk_one_ne_mk_zero_one (x : K) :
    mk K ![1, x] (by simp) ≠ mk K ![0, 1] (by simp) := by
  simp [mk_eq_mk_iff_det_eq_zero, Matrix.det_fin_two]

/-- The point `[0 : 1]` of the projective line is never a point `[1 : x]`. -/
@[simp]
theorem mk_zero_one_ne_mk_one (x : K) :
    mk K ![0, 1] (by simp) ≠ mk K ![1, x] (by simp) :=
  (mk_one_ne_mk_zero_one x).symm

/-- Two points `[1 : x]` and `[1 : y]` of the projective line coincide exactly when `x = y`. -/
@[simp]
theorem mk_one_eq_mk_one_iff {x y : K} :
    mk K ![1, x] (by simp) = mk K ![1, y] (by simp) ↔ x = y := by
  simp [mk_eq_mk_iff_det_eq_zero, Matrix.det_fin_two, sub_eq_zero, eq_comm]

/-- Every point of the projective line other than `[0 : 1]` is `[1 : y]` for some `y`. -/
theorem exists_eq_mk_one_of_ne {p : Projectivization K (Fin 2 → K)}
    (hp : p ≠ mk K ![0, 1] (by simp)) : ∃ y : K, p = mk K ![1, y] (by simp) := by
  induction p using ind with | h v hv =>
  have h0 : v 0 ≠ 0 := by
    intro h0
    refine hp ((mk_eq_mk_iff_det_eq_zero _ _).2 ?_)
    simp [Matrix.det_fin_two, h0]
  refine ⟨v 1 / v 0, (mk_eq_mk_iff_det_eq_zero _ _).2 ?_⟩
  simp [Matrix.det_fin_two, mul_div_cancel₀ _ h0]

/-- The line of the image of a projective point under an injective semilinear map is the image
of its line. -/
@[simp]
theorem submodule_map {D E V W : Type*} [DivisionRing D] [DivisionRing E] [AddCommGroup V]
    [Module D V] [AddCommGroup W] [Module E W] {σ : D →+* E} [RingHomSurjective σ]
    (f : V →ₛₗ[σ] W) (hf : Function.Injective f) (x : Projectivization D V) :
    (map f hf x).submodule = x.submodule.map f := by
  induction x using ind with
  | h v hv => simp [map_mk, submodule_mk, Submodule.map_span]

section RangeMap

variable {D D' E V U W : Type*} [DivisionRing D] [DivisionRing D'] [DivisionRing E]
  [AddCommGroup V] [Module D V] [AddCommGroup U] [Module D' U] [AddCommGroup W] [Module E W]
  {σ : D →+* E} [RingHomSurjective σ] {τ : D' →+* E} [RingHomSurjective τ]

/-- **The points of the image of an injective semilinear map** `f` are the lines contained in the
range of `f`. -/
theorem mem_range_map_iff {f : V →ₛₗ[σ] W} (hf : Function.Injective f) (p : Projectivization E W) :
    p ∈ Set.range (map f hf) ↔ p.submodule ≤ LinearMap.range f := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    rw [submodule_map]
    exact LinearMap.map_le_range
  induction p using ind with | h w hw =>
  obtain ⟨v, rfl⟩ := (submodule_mk_le_iff hw).1 h
  have hv : v ≠ 0 := by
    rintro rfl
    exact hw (map_zero f)
  exact ⟨mk D v hv, map_mk f hf v hv⟩

/-- **The image of an injective semilinear map** `f` on projective spaces is the projectivization
of the range of `f`. -/
theorem range_map {f : V →ₛₗ[σ] W} (hf : Function.Injective f) :
    Set.range (map f hf) = (LinearMap.range f).projectivization := by
  ext p
  rw [mem_range_map_iff, SetLike.mem_coe, Submodule.mem_projectivization_iff_submodule_le]

/-- Two injective semilinear maps induce maps of projective spaces with the same image exactly when
they have the same range. -/
theorem range_map_eq_range_map_iff {f : V →ₛₗ[σ] W} {g : U →ₛₗ[τ] W} (hf : Function.Injective f)
    (hg : Function.Injective g) :
    Set.range (map f hf) = Set.range (map g hg) ↔ LinearMap.range f = LinearMap.range g := by
  refine ⟨fun h ↦ SetLike.ext fun w ↦ ?_, fun h ↦ Set.ext fun p ↦ ?_⟩
  · rcases eq_or_ne w 0 with rfl | hw
    · simp only [zero_mem]
    rw [← submodule_mk_le_iff hw, ← submodule_mk_le_iff hw, ← mem_range_map_iff hf,
      ← mem_range_map_iff hg, h]
  · rw [mem_range_map_iff, mem_range_map_iff, h]

/-- An injective semilinear map over a surjective ring homomorphism is surjective exactly when
the map it induces on projective spaces is surjective. -/
theorem surjective_map_iff {f : V →ₛₗ[σ] W} (hf : Function.Injective f) :
    Function.Surjective (map f hf) ↔ Function.Surjective f := by
  refine ⟨fun h w ↦ ?_, fun h p ↦ (mem_range_map_iff hf p).2 ?_⟩
  · rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨0, map_zero f⟩
    exact (submodule_mk_le_iff hw).1 ((mem_range_map_iff hf (mk E w hw)).1 (h _))
  · rw [LinearMap.range_eq_top.2 h]
    exact le_top

end RangeMap

end Projectivization

namespace LinearEquiv

open Projectivization

variable {K L M V W U : Type*} [DivisionRing K] [DivisionRing L] [DivisionRing M]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W] [AddCommGroup U] [Module M U]
  {σ : K →+* L} {σ' : L →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- A semilinear equivalence `f : V ≃ₛₗ[σ] W` induces a bijection of projective spaces, sending
the line of `v` to the line of `f v`. -/
def mapProjectivization (f : V ≃ₛₗ[σ] W) : Projectivization K V ≃ Projectivization L W where
  toFun := map (f : V →ₛₗ[σ] W) f.injective
  invFun := map (f.symm : W →ₛₗ[σ'] V) f.symm.injective
  left_inv x := by
    induction x using ind with | h v hv => simp [map_mk]
  right_inv x := by
    induction x using ind with | h v hv => simp [map_mk]

/-- `mapProjectivization f` is `Projectivization.map f`. -/
theorem mapProjectivization_apply (f : V ≃ₛₗ[σ] W) (x : Projectivization K V) :
    mapProjectivization f x = map (f : V →ₛₗ[σ] W) f.injective x :=
  (rfl)

/-- `mapProjectivization f` sends the line of `v` to the line of `f v`. -/
@[simp]
theorem mapProjectivization_mk (f : V ≃ₛₗ[σ] W) (v : V) (hv : v ≠ 0) :
    mapProjectivization f (Projectivization.mk K v hv) =
      Projectivization.mk L (f v) (by simpa using hv) :=
  (rfl)

/-- The inverse of `mapProjectivization f` is induced by the inverse of `f`. -/
@[simp]
theorem mapProjectivization_symm (f : V ≃ₛₗ[σ] W) :
    (mapProjectivization f).symm = mapProjectivization f.symm :=
  (rfl)

/-- The identity induces the identity of projective space. -/
@[simp]
theorem mapProjectivization_refl :
    mapProjectivization (LinearEquiv.refl K V) = Equiv.refl (Projectivization K V) := by
  ext x
  induction x using ind with | h v hv => rfl

section Trans

variable {τ : L →+* M} {τ' : M →+* L} [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]
  {ρ : K →+* M} {ρ' : M →+* K} [RingHomCompTriple σ τ ρ] [RingHomCompTriple τ' σ' ρ']
  [RingHomInvPair ρ ρ'] [RingHomInvPair ρ' ρ]

/-- Applying the projective maps of `f` and `g` successively is applying the projective map
of their composite `f.trans g`. -/
@[simp]
theorem mapProjectivization_mapProjectivization (f : V ≃ₛₗ[σ] W) (g : W ≃ₛₗ[τ] U)
    (x : Projectivization K V) :
    mapProjectivization g (mapProjectivization f x) = mapProjectivization (f.trans g) x := by
  induction x using ind with | h v hv => rfl

/-- The bijection induced by a composite of semilinear equivalences is the composite of the
induced bijections. -/
@[simp]
theorem mapProjectivization_trans (f : V ≃ₛₗ[σ] W) (g : W ≃ₛₗ[τ] U) :
    (mapProjectivization f).trans (mapProjectivization g) = mapProjectivization (f.trans g) :=
  Equiv.ext (mapProjectivization_mapProjectivization f g)

end Trans

/-- The line of the image of a point under `mapProjectivization f` is the image of its line. -/
@[simp]
theorem submodule_mapProjectivization (f : V ≃ₛₗ[σ] W) (x : Projectivization K V) :
    (mapProjectivization f x).submodule = x.submodule.map (f : V →ₛₗ[σ] W) :=
  submodule_map _ f.injective x

end LinearEquiv

namespace Projectivization

/-- A bijective semilinear map induces a bijection of projective spaces. -/
theorem map_bijective {K L V W : Type*} [DivisionRing K] [DivisionRing L] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module L W] {σ : K →+* L} {σ' : L →+* K} [RingHomInvPair σ σ']
    [RingHomInvPair σ' σ] {f : V →ₛₗ[σ] W} (hf : Function.Bijective f) :
    Function.Bijective (map f hf.injective) :=
  (LinearEquiv.ofBijective f hf).mapProjectivization.bijective

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A vector lies on the line of a point exactly when it is zero or spans that point. -/
theorem mem_submodule_iff {x : Projectivization K V} {v : V} :
    v ∈ x.submodule ↔ ∀ hv : v ≠ 0, mk K v hv = x := by
  induction x using ind with | h w hw =>
  by_cases hv : v = 0
  · simp [hv]
  · simp [hv, submodule_mk, mk_eq_mk_iff_mem_span hv hw]

/-- The chosen representative of a point lies on the line spanned by the chosen representative of
another point exactly when the two points are equal. -/
@[simp]
theorem rep_mem_span_rep_iff {p q : Projectivization K V} : p.rep ∈ K ∙ q.rep ↔ p = q := by
  rw [← submodule_eq, mem_submodule_iff]
  exact ⟨fun h => p.mk_rep ▸ h p.rep_ne_zero, fun h _ => by rw [mk_rep, h]⟩

/-- Rescaling an injective semilinear map by a nonzero scalar does not change the induced map of
projective spaces. -/
theorem map_smul_eq_map {K L V W : Type*} [DivisionRing K] [Field L] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module L W] {σ : K →+* L} {f : V →ₛₗ[σ] W}
    (hf : Function.Injective f) {c : L} (hcf : Function.Injective (c • f)) :
    map (c • f) hcf = map f hf := by
  funext x
  induction x using ind with | h v hv =>
  rw [map_mk, map_mk, mk_eq_mk_iff']
  exact ⟨c, by simp⟩

/-! ### Representatives normalized by a linear form -/

section NormalizedRep

/-- The representative `(f x.rep)⁻¹ • x.rep` of a point `x` of `ℙ K V` normalized by a linear
form `f`. Where `f` does not vanish at `x` it is the unique vector of the line `x` on which `f`
takes the value `1` (`Projectivization.eq_normalizedRep_of_mem_submodule`); elsewhere it is `0`
(`Projectivization.normalizedRep_eq_zero_iff`). -/
noncomputable def normalizedRep (f : V →ₗ[K] K) (x : Projectivization K V) : V :=
  (f x.rep)⁻¹ • x.rep

theorem normalizedRep_def (f : V →ₗ[K] K) (x : Projectivization K V) :
    normalizedRep f x = (f x.rep)⁻¹ • x.rep :=
  (rfl)

/-- In homogeneous coordinates the normalized representative of `[v]` is `(f v)⁻¹ • v`, whatever
the representative `v`. -/
@[simp]
theorem normalizedRep_mk (f : V →ₗ[K] K) {v : V} (hv : v ≠ 0) :
    normalizedRep f (mk K v hv) = (f v)⁻¹ • v := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K v hv
  rw [normalizedRep_def, ← ha]
  simp [Units.smul_def, mul_smul]

/-- The normalized representative vanishes exactly off the set where `f` does not vanish. -/
@[simp]
theorem normalizedRep_eq_zero_iff {f : V →ₗ[K] K} {x : Projectivization K V} :
    normalizedRep f x = 0 ↔ x ∉ linearProjectionDomain f := by
  simp [normalizedRep_def, mem_linearProjectionDomain_iff, x.rep_ne_zero]

/-- Where `f` vanishes, the normalized representative is `0`. -/
theorem normalizedRep_of_notMem {f : V →ₗ[K] K} {x : Projectivization K V}
    (hx : x ∉ linearProjectionDomain f) : normalizedRep f x = 0 :=
  normalizedRep_eq_zero_iff.2 hx

/-- The normalized representative lies on the line of the point. -/
theorem normalizedRep_mem_submodule (f : V →ₗ[K] K) (x : Projectivization K V) :
    normalizedRep f x ∈ x.submodule := by
  induction x using ind with | h v hv =>
  rw [normalizedRep_mk, submodule_mk]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

/-- Where `f` does not vanish, it takes the value `1` on the normalized representative. -/
theorem apply_normalizedRep {f : V →ₗ[K] K} {x : Projectivization K V}
    (hx : x ∈ linearProjectionDomain f) : f (normalizedRep f x) = 1 := by
  rw [mem_linearProjectionDomain_iff] at hx
  rw [normalizedRep_def, map_smul, smul_eq_mul, inv_mul_cancel₀ hx]

/-- Where `f` does not vanish, the normalized representative is nonzero. -/
theorem normalizedRep_ne_zero {f : V →ₗ[K] K} {x : Projectivization K V}
    (hx : x ∈ linearProjectionDomain f) : normalizedRep f x ≠ 0 :=
  fun h ↦ normalizedRep_eq_zero_iff.1 h hx

/-- Where `f` does not vanish, the normalized representative represents the point. -/
@[simp]
theorem mk_normalizedRep {f : V →ₗ[K] K} {x : Projectivization K V}
    (hx : x ∈ linearProjectionDomain f) :
    mk K (normalizedRep f x) (normalizedRep_ne_zero hx) = x :=
  mem_submodule_iff.1 (normalizedRep_mem_submodule f x) _

/-- Where `f` does not vanish, the normalized representative spans the line of the point. -/
theorem span_singleton_normalizedRep {f : V →ₗ[K] K} {x : Projectivization K V}
    (hx : x ∈ linearProjectionDomain f) : K ∙ normalizedRep f x = x.submodule := by
  conv_rhs => rw [← mk_normalizedRep hx]
  rw [submodule_mk]

/-- **The normalized representative is unique**: a vector of the line `x` on which `f` takes the
value `1` is the normalized representative of `x`. -/
theorem eq_normalizedRep_of_mem_submodule {f : V →ₗ[K] K} {x : Projectivization K V} {v : V}
    (hv : v ∈ x.submodule) (hfv : f v = 1) : v = normalizedRep f x := by
  induction x using ind with | h w hw =>
  rw [submodule_mk, Submodule.mem_span_singleton] at hv
  obtain ⟨c, rfl⟩ := hv
  rw [map_smul, smul_eq_mul] at hfv
  rw [normalizedRep_mk, eq_inv_of_mul_eq_one_left hfv]

end NormalizedRep

end Projectivization

namespace Submodule

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A projective point lies in the projectivization of a submodule exactly when its representative
lies in the submodule. -/
theorem mem_projectivization_iff_rep_mem (s : Submodule K V) (x : Projectivization K V) :
    x ∈ s.projectivization ↔ x.rep ∈ s := by
  rw [← mk_mem_projectivization_iff s x.rep_ne_zero, Projectivization.mk_rep]

end Submodule
