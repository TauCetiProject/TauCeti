/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# Orthogonal families and orthogonal complements

An indexed family `v` is orthogonal for a sesquilinear map `B` when `B (v i) (v j) = 0` for
`i ≠ j`. Rescaling each member of the family by a scalar keeps it orthogonal; in particular
rescaling the members of a basis by units, as in `Module.Basis.unitsSMul`, gives an orthogonal
basis. The Gram matrix of `B` in an orthogonal basis `b` is the diagonal matrix of the values
`B (b i) (b i)`.

The orthogonal complement `Submodule.orthogonalBilin B S` has a chirality: it consists of the
`y` with `B x y = 0` for all `x ∈ S`. For a reflexive form, such as a hermitian or an
alternating one, exchanging the two arguments of `B` does not change it. The orthogonal complement
of the range of a linear map `f` consists of the `y` with `B (f a) y = 0` for all `a`.

Two linear maps `π` and `ι` are adjoint for pairings `B` and `C` when `C (π x) z = B x (ι z)`.
Adjointness relates the orthogonal complements of images and preimages. The definition
`Submodule.quotientPairing` is the pairing that `B` induces between `M ⧸ S` and the orthogonal
complement of `S`.

## Main results

* `LinearMap.IsOrthoᵢ.smul`: rescaling the members of an orthogonal family keeps it orthogonal.
* `LinearMap.IsOrthoᵢ.unitsSMul`: rescaling an orthogonal basis by units keeps it orthogonal.
* `LinearMap.IsOrthoᵢ.toMatrix₂_eq_diagonal`: the Gram matrix in an orthogonal basis is diagonal.
* `LinearMap.IsRefl.orthogonalBilin_flip`: for a reflexive form `B`, the orthogonal complements
  for `B` and for `B.flip` agree.
* `Submodule.orthogonalBilin_inf_orthogonalBilin_flip`: for finite-dimensional `X`,
  the right orthogonal of `S ∩ ᗮX` is `Sᗮ + X`.
* `Submodule.mem_orthogonalBilin_range`: membership in the orthogonal complement of the range of
  a linear map.
* `Submodule.orthogonalBilin_map_eq_comap_orthogonalBilin`: for adjoint maps, the orthogonal
  complement of an image is the preimage of the orthogonal complement.
* `Submodule.orthogonalBilin_comap_eq_map_orthogonalBilin`: for adjoint maps and two double
  orthogonal identities, the orthogonal complement of a preimage is the image of the orthogonal
  complement.
* `LinearMap.commute_projection_orthogonalBilin`: the orthogonal projection to a submodule that is
  stable under an operator and its adjoint commutes with the operator.
* `Submodule.quotientPairing`: the induced pairing between `M ⧸ S` and the orthogonal complement
  of `S`.
* `Submodule.injective_quotientPairing`, `Submodule.injective_flip_quotientPairing`: criteria for
  the induced pairing to be injective in each variable.
* `Submodule.isPerfPair_quotientPairing`: over a self-injective commutative ring, a perfect
  pairing induces a perfect pairing between `M ⧸ S` and the orthogonal complement of `S`, if `S`
  contains its double orthogonal complement.
* `Submodule.orthogonalBilin_compr₂_of_injective`: composing a pairing with an injective
  linear map preserves orthogonal complements.
* `LinearEquiv.map_orthogonalBilin`: a linear equivalence carrying one form to another, up to an
  injective map of values, carries orthogonal complements to orthogonal complements.
* `Submodule.map_comap_orthogonalBilin_of_isometry` and
  `Submodule.finrank_inf_orthogonalBilin_eq_of_isometry`: a linear isomorphism of subspaces
  carrying one form to the other, up to an injective map of values, matches the radicals
  `W ∩ W^⊥` of the restricted forms.
-/

public section

open Module

namespace LinearMap.IsOrthoᵢ

variable {R R₁ M M₁ ι : Type*} [CommSemiring R] [CommSemiring R₁] [AddCommMonoid M₁]
  [Module R₁ M₁] [AddCommMonoid M] [Module R M] {I₁ I₁' : R₁ →+* R}
  {B : M₁ →ₛₗ[I₁] M₁ →ₛₗ[I₁'] M}

/-- Rescaling the members of an orthogonal family keeps it orthogonal. -/
theorem smul {v : ι → M₁} (hv : B.IsOrthoᵢ v) (c : ι → R₁) : B.IsOrthoᵢ fun i => c i • v i := by
  intro i j hij
  simp only [Function.onFun, map_smulₛₗ, LinearMap.smul_apply, LinearMap.isOrthoᵢ_def.1 hv i j hij,
    smul_zero]

/-- Rescaling the members of an orthogonal basis by units keeps it orthogonal. -/
theorem unitsSMul {b : Basis ι R₁ M₁} (hb : B.IsOrthoᵢ b) (c : ι → R₁ˣ) :
    B.IsOrthoᵢ (b.unitsSMul c) := by
  have h : ⇑(b.unitsSMul c) = fun i => (c i : R₁) • b i :=
    funext fun i => by rw [Basis.unitsSMul_apply, Units.smul_def]
  rw [h]
  exact hb.smul _

section toMatrix₂

variable {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] {σ₁ σ₂ : R →+* R} [Fintype ι] [DecidableEq ι]

/-- The Gram matrix of a sesquilinear map in an orthogonal basis `b` is the diagonal matrix of the
values `B (b i) (b i)`. -/
theorem toMatrix₂_eq_diagonal {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] N} {b : Basis ι R M}
    (hb : B.IsOrthoᵢ b) : toMatrix₂ b b B = Matrix.diagonal fun i ↦ B (b i) (b i) := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij, hb hij]

end toMatrix₂

end LinearMap.IsOrthoᵢ

namespace LinearMap.IsRefl

variable {R R₁ M M₁ : Type*} [CommSemiring R] [CommSemiring R₁] [AddCommMonoid M₁]
  [Module R₁ M₁] [AddCommMonoid M] [Module R M] {I₁ I₂ : R₁ →+* R}
  {B : M₁ →ₛₗ[I₁] M₁ →ₛₗ[I₂] M}

/-- For a reflexive form `B`, the orthogonal complement of `S` does not depend on the argument of
`B` in which `S` is placed. -/
theorem orthogonalBilin_flip (hB : B.IsRefl) (S : Submodule R₁ M₁) :
    S.orthogonalBilin B.flip = S.orthogonalBilin B := by
  ext y
  simp only [Submodule.mem_orthogonalBilin, flip_apply]
  exact forall₂_congr fun x _ ↦ hB.eq_iff

end LinearMap.IsRefl

namespace Submodule

section Field

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- For a finite-dimensional subspace `X`, imposing orthogonality to `X` on `S` enlarges
the orthogonal of `S` by exactly `X`. The two orthogonals use opposite sides of the pairing. -/
theorem orthogonalBilin_inf_orthogonalBilin_flip (S : Submodule K M) (B : M →ₗ[K] N →ₗ[K] K)
    (X : Submodule K N) [FiniteDimensional K X] :
    (S ⊓ X.orthogonalBilin B.flip).orthogonalBilin B = S.orthogonalBilin B ⊔ X := by
  rw [← comap_dualAnnihilator_eq_orthogonalBilin B, Subspace.dualAnnihilator_inf_eq,
    ← dualCoannihilator_map_eq_orthogonalBilin (B := B.flip) X,
    Subspace.dualCoannihilator_dualAnnihilator_eq, ← comap_dualAnnihilator_eq_orthogonalBilin B S]
  have h := comap_map_sup_of_comap_le (p := S.dualAnnihilator.comap B.flip ⊔ X)
    (f := B.flip) (q := S.dualAnnihilator) le_sup_left
  rwa [map_sup, sup_right_comm, sup_eq_right.mpr (map_comap_le B.flip S.dualAnnihilator)] at h

/-- For a scalar-valued pairing, the left orthogonal of the right orthogonal of a
finite-dimensional subspace is its sum with the left kernel of the pairing. -/
theorem orthogonalBilin_flip_orthogonalBilin (X : Submodule K M) [FiniteDimensional K X]
    (B : M →ₗ[K] N →ₗ[K] K) :
    (X.orthogonalBilin B).orthogonalBilin B.flip = X ⊔ B.ker := by
  simpa only [LinearMap.flip_flip, top_inf_eq, orthogonalBilin_top_eq_ker, sup_comm] using
    (⊤ : Submodule K N).orthogonalBilin_inf_orthogonalBilin_flip B.flip X

end Field

section Range

variable {R R₁ R₂ M M₁ M₂ N : Type*} [CommSemiring R] [CommSemiring R₁] [CommSemiring R₂]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M₁] [Module R₁ M₁] [AddCommMonoid M₂]
  [Module R₂ M₂] [AddCommMonoid N] [Module R₁ N] {I₁ : R₁ →+* R} {I₂ : R₂ →+* R}
  {B : M₁ →ₛₗ[I₁] M₂ →ₛₗ[I₂] M}

/-- A vector is orthogonal to the range of a linear map `f` exactly when it pairs to zero with
every `f a`. -/
theorem mem_orthogonalBilin_range {f : N →ₗ[R₁] M₁} {y : M₂} :
    y ∈ (LinearMap.range f).orthogonalBilin B ↔ ∀ a, B (f a) y = 0 := by
  simp only [mem_orthogonalBilin, LinearMap.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]

end Range

section Adjoint

variable {R R₁ R₂ M M' N N' P : Type*} [CommSemiring R] [CommSemiring R₁] [CommSemiring R₂]
  [AddCommMonoid M] [Module R₁ M] [AddCommMonoid M'] [Module R₁ M'] [AddCommMonoid N]
  [Module R₂ N] [AddCommMonoid N'] [Module R₂ N'] [AddCommMonoid P] [Module R P]
  {I₁ : R₁ →+* R} {I₂ : R₂ →+* R} {B : M →ₛₗ[I₁] N →ₛₗ[I₂] P}
  {C : M' →ₛₗ[I₁] N' →ₛₗ[I₂] P} {π : M →ₗ[R₁] M'} {ι : N' →ₗ[R₂] N}

/-- If `π` and `ι` are adjoint for the pairings `B` and `C`, then the orthogonal complement of
the image of `F` under `π` is the preimage under `ι` of the orthogonal complement of `F`. -/
theorem orthogonalBilin_map_eq_comap_orthogonalBilin (h : ∀ x z, C (π x) z = B x (ι z))
    (F : Submodule R₁ M) :
    (F.map π).orthogonalBilin C = (F.orthogonalBilin B).comap ι := by
  ext z
  simp [h]

/-- If `π` and `ι` are adjoint for the pairings `B` and `C`, then the orthogonal complement of
the preimage of `G` under `π` is the image under `ι` of the orthogonal complement of `G`,
provided that `G` and that image are equal to their double orthogonal complements. -/
theorem orthogonalBilin_comap_eq_map_orthogonalBilin (h : ∀ x z, C (π x) z = B x (ι z))
    (G : Submodule R₁ M') (hG : (G.orthogonalBilin C).orthogonalBilin C.flip = G)
    (hι : (((G.orthogonalBilin C).map ι).orthogonalBilin B.flip).orthogonalBilin B =
      (G.orthogonalBilin C).map ι) :
    (G.comap π).orthogonalBilin B = (G.orthogonalBilin C).map ι := by
  rw [← hι, orthogonalBilin_map_eq_comap_orthogonalBilin (B := C.flip) (C := B.flip)
    fun z x ↦ (h x z).symm, hG]

/-- Let `T'` be adjoint to `T` for the form `B`, and let the submodule `X` be complemented by its
orthogonal for `B`. If `T` and `T'` preserve `X`, the orthogonal projection to `X` commutes with
`T`. -/
theorem _root_.LinearMap.commute_projection_orthogonalBilin {R K V P : Type*} [CommSemiring R]
    [CommRing K] [AddCommGroup V] [Module K V] [AddCommMonoid P] [Module R P] {σ τ : K →+* R}
    {B : V →ₛₗ[σ] V →ₛₗ[τ] P} {X : Submodule K V} (hX : IsCompl X (X.orthogonalBilin B))
    {T T' : Module.End K V} (h : ∀ v w, B (T' v) w = B v (T w)) (hT : ∀ x ∈ X, T x ∈ X)
    (hT' : ∀ x ∈ X, T' x ∈ X) : Commute (X.projection _ hX) T := by
  rw [LinearMap.IsIdempotentElem.commute_iff (Submodule.isIdempotentElem_projection _),
    Submodule.range_projection, Submodule.ker_projection, Module.End.mem_invtSubmodule,
    Module.End.mem_invtSubmodule]
  exact ⟨hT, fun y hy ↦ Submodule.mem_orthogonalBilin.2 fun x hx ↦
    (h x y).symm.trans (Submodule.mem_orthogonalBilin.1 hy _ (hT' x hx))⟩

end Adjoint

section Quotient

variable {R R₁ R₂ M N P : Type*} [CommRing R] [CommRing R₁] [CommSemiring R₂]
  [AddCommGroup M] [Module R₁ M] [AddCommMonoid N] [Module R₂ N] [AddCommGroup P] [Module R P]
  {I₁ : R₁ →+* R} {I₂ : R₂ →+* R}

/-- The pairing between `M ⧸ S` and the orthogonal complement of `S` that is induced by the
sesquilinear map `B`. -/
def quotientPairing (S : Submodule R₁ M) (B : M →ₛₗ[I₁] N →ₛₗ[I₂] P) :
    M ⧸ S →ₛₗ[I₁] S.orthogonalBilin B →ₛₗ[I₂] P :=
  S.liftQ (B.compl₂ (S.orthogonalBilin B).subtype) fun x hx ↦ by
    rw [LinearMap.mem_ker]
    ext y
    exact y.property x hx

/-- The induced pairing takes the class of `x` and an orthogonal `y` to `B x y`. -/
@[simp]
theorem quotientPairing_mk_apply (S : Submodule R₁ M) (B : M →ₛₗ[I₁] N →ₛₗ[I₂] P) (x : M)
    (y : S.orthogonalBilin B) : S.quotientPairing B (Quotient.mk x) y = B x y := by
  simp [quotientPairing]

/-- The induced pairing is injective in the quotient variable if the double orthogonal complement
of `S` is contained in `S`. -/
theorem injective_quotientPairing (S : Submodule R₁ M) {B : M →ₛₗ[I₁] N →ₛₗ[I₂] P}
    (h : (S.orthogonalBilin B).orthogonalBilin B.flip ≤ S) :
    Function.Injective (S.quotientPairing B) := by
  refine LinearMap.ker_eq_bot.mp (S.ker_liftQ_eq_bot _ _ fun x hx ↦ h ?_)
  rw [mem_orthogonalBilin_iff_le_ker_flip, LinearMap.flip_flip,
    LinearMap.le_ker_iff_comp_subtype_eq_zero]
  exact LinearMap.mem_ker.mp hx

/-- The induced pairing is injective in the orthogonal variable if `B.flip` is injective. -/
theorem injective_flip_quotientPairing (S : Submodule R₁ M) {B : M →ₛₗ[I₁] N →ₛₗ[I₂] P}
    (h : Function.Injective B.flip) : Function.Injective (S.quotientPairing B).flip := by
  intro y z hyz
  apply Subtype.ext
  apply h
  ext x
  simpa using LinearMap.congr_fun hyz (Quotient.mk x)

/-- Over a commutative ring that is injective as a module over itself, a perfect pairing `B`
induces a perfect pairing between `M ⧸ S` and the orthogonal complement of `S`, if the double
orthogonal complement of `S` is contained in `S`. -/
theorem isPerfPair_quotientPairing {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (hR : Module.Baer R R) (S : Submodule R M)
    {B : M →ₗ[R] N →ₗ[R] R} [B.IsPerfPair]
    (h : (S.orthogonalBilin B).orthogonalBilin B.flip ≤ S) : (S.quotientPairing B).IsPerfPair := by
  have hB := LinearMap.IsPerfPair.bijective_right B
  refine ⟨⟨S.injective_quotientPairing h, fun g ↦ ?_⟩,
    ⟨S.injective_flip_quotientPairing hB.injective, fun g ↦ ?_⟩⟩
  · obtain ⟨g', hg⟩ := hR.extension_property _ (S.orthogonalBilin B).injective_subtype g
    obtain ⟨x, rfl⟩ := (LinearMap.IsPerfPair.bijective_left B).surjective g'
    refine ⟨Quotient.mk x, ?_⟩
    ext y
    simpa using LinearMap.congr_fun hg y
  · obtain ⟨y, hy⟩ := hB.surjective (g ∘ₗ S.mkQ)
    have hy' (x : M) : B x y = g (Quotient.mk x) := LinearMap.congr_fun hy x
    refine ⟨⟨y, fun x hx ↦ ?_⟩, ?_⟩
    · rw [hy', (Quotient.mk_eq_zero S).mpr hx, map_zero]
    · ext x
      simpa using hy' x

end Quotient

/-- Composing a bilinear map with an injective map of its values does not change orthogonals. -/
theorem orthogonalBilin_compr₂_of_injective {R M₁ M₂ Q Q' : Type*} [CommSemiring R]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid Q] [Module R Q] [AddCommMonoid Q'] [Module R Q']
    {B : M₁ →ₗ[R] M₂ →ₗ[R] Q} {e : Q →ₗ[R] Q'} (he : Function.Injective e) (W : Submodule R M₁) :
    W.orthogonalBilin (B.compr₂ e) = W.orthogonalBilin B := by
  ext v
  simp only [mem_orthogonalBilin, LinearMap.compr₂_apply]
  exact forall₂_congr fun w _ ↦ by rw [← map_zero e, he.eq_iff]

/-- **Orthogonals are natural.** A linear equivalence `e : M ≃ M'` that carries `B` to `B'` up to an
injective linear map `eQ` of the value modules, `B' (e u) (e v) = eQ (B u v)`, carries the
orthogonal complement of `W` for `B` onto the orthogonal complement of `e(W)` for `B'`. -/
theorem _root_.LinearEquiv.map_orthogonalBilin {R M M' Q Q' : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M'] [AddCommMonoid Q] [Module R Q]
    [AddCommMonoid Q'] [Module R Q'] {I₁ I₂ : R →+* R} {B : M →ₛₗ[I₁] M →ₛₗ[I₂] Q}
    {B' : M' →ₛₗ[I₁] M' →ₛₗ[I₂] Q'} (e : M ≃ₗ[R] M') {eQ : Q →ₗ[R] Q'}
    (heQ : Function.Injective eQ) (he : ∀ u v, B' (e u) (e v) = eQ (B u v)) (W : Submodule R M) :
    (W.orthogonalBilin B).map (e : M →ₗ[R] M') = (W.map (e : M →ₗ[R] M')).orthogonalBilin B' := by
  ext y
  obtain ⟨v, rfl⟩ := e.surjective y
  rw [mem_map_equiv, LinearEquiv.symm_apply_apply, mem_orthogonalBilin, mem_orthogonalBilin]
  refine ⟨fun h _ hw' ↦ ?_, fun h w hw ↦ heQ ?_⟩
  · obtain ⟨w, hw, rfl⟩ := hw'
    rw [LinearEquiv.coe_toLinearMap, he, h w hw, map_zero]
  · rw [← he, map_zero]
    exact h _ (mem_map_of_mem hw)

section Isometry

variable {R M M' Q Q' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M']
  [Module R M'] [AddCommMonoid Q] [Module R Q] [AddCommMonoid Q'] [Module R Q']
  {B : M →ₗ[R] M →ₗ[R] Q} {B' : M' →ₗ[R] M' →ₗ[R] Q'} {W : Submodule R M} {W' : Submodule R M'}
  {c : Q →ₗ[R] Q'}

/-- A linear isomorphism `L : W ≃ W'` with `B'(L x, L y) = c (B(x, y))`, for an injective `c`,
maps the radical `W ∩ W^⊥` of `B` restricted to `W` onto the radical `W' ∩ W'^⊥` of `B'`
restricted to `W'`, both seen inside `W` and `W'`. -/
theorem map_comap_orthogonalBilin_of_isometry (hc : Function.Injective c) (L : W ≃ₗ[R] W')
    (hL : ∀ x y : W, B' (L x) (L y) = c (B x y)) :
    ((W.orthogonalBilin B).comap W.subtype).map (L : W →ₗ[R] W') =
      (W'.orthogonalBilin B').comap W'.subtype := by
  ext y
  obtain ⟨x, rfl⟩ := L.surjective y
  simp only [mem_map_equiv, LinearEquiv.symm_apply_apply, mem_comap, subtype_apply,
    mem_orthogonalBilin]
  refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · obtain ⟨m, hm⟩ := L.surjective ⟨n, hn⟩
    have hnm : (L m : M') = n := congrArg Subtype.val hm
    rw [← hnm, hL, h m m.property, map_zero]
  · exact hc (by rw [← hL ⟨n, hn⟩ x, h _ (L ⟨n, hn⟩).property, map_zero])

/-- A linear isomorphism `L : W ≃ W'` with `B'(L x, L y) = c (B(x, y))`, for an injective `c`,
matches the radicals of the restricted forms, so `W ∩ W^⊥` and `W' ∩ W'^⊥` have the same
dimension. -/
theorem finrank_inf_orthogonalBilin_eq_of_isometry (hc : Function.Injective c)
    (L : W ≃ₗ[R] W') (hL : ∀ x y : W, B' (L x) (L y) = c (B x y)) :
    Module.finrank R ↥(W ⊓ W.orthogonalBilin B) =
      Module.finrank R ↥(W' ⊓ W'.orthogonalBilin B') := by
  rw [← map_comap_subtype, ← map_comap_subtype, finrank_map_subtype_eq, finrank_map_subtype_eq,
    ← map_comap_orthogonalBilin_of_isometry hc L hL, LinearEquiv.finrank_map_eq]

end Isometry

end Submodule
