/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Galois
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
-- Proof-only: the dual commutes with base change.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.BaseChange

/-!
# Galois conjugation of morphisms of elliptic curves

Let `W₁` and `W₂` be Weierstrass curves over `F` and `K / F` an extension of fields. Galois
conjugation of isogenies `TauCeti.Isogeny.galoisConj` extends to the morphisms
`TauCeti.Isogeny.Hom (W₁⁄K) (W₂⁄K)`, sending the zero morphism to zero. It is base change along the
automorphism, once the base change of `Wᵢ⁄K` along `σ` is identified with `Wᵢ⁄K`
(`TauCeti.Isogeny.Hom.heq_map_galoisConj`), so it inherits every compatibility of base change: it
respects sums, composites, identities, degrees and duals, and it intertwines the actions on points
with the action of `σ` on coordinates. On the endomorphisms of `W⁄K` it is therefore an action of
`Aut(K / F)` by ring automorphisms, `TauCeti.Isogeny.Hom.galoisAction`; the endomorphisms defined
over `F` are fixed by it.

## Main definitions

* `TauCeti.Isogeny.Hom.galoisConj`: conjugation of a morphism by `σ ∈ Aut(K / F)`.
* `TauCeti.Isogeny.Hom.galoisAction`: the action of `Aut(K / F)` on the endomorphism ring of `W⁄K`
  by ring automorphisms.

## Main results

* `TauCeti.Isogeny.Hom.heq_map_galoisConj`: conjugation by `σ` is base change along `σ`.
* `TauCeti.Isogeny.Hom.galoisConj_galoisConj`, `TauCeti.Isogeny.Hom.galoisConj_add` and
  `TauCeti.Isogeny.Hom.galoisConj_comp`: conjugation is an action, additive and functorial.
* `TauCeti.Isogeny.Hom.degree_galoisConj` and `TauCeti.Isogeny.Hom.dual_galoisConj`: conjugation
  preserves degrees and commutes with duals.
* `TauCeti.Isogeny.Hom.differentialScalar_galoisConj`: conjugation acts on the differential scalar
  through the automorphism, `[f^σ] = σ([f])`.
* `TauCeti.Isogeny.Hom.galoisConj_eq_self_iff`: in characteristic zero, a morphism is fixed by
  conjugation exactly when its differential scalar is.
* `TauCeti.Isogeny.Hom.pointMap_galoisConj`: the conjugate of `f` sends `σ(P)` to `σ(f P)`.
* `TauCeti.Isogeny.Hom.galoisConj_map_algebraMap`: morphisms defined over `F` are fixed.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4 and III.6.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, II.2.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauCeti.Isogeny.Hom

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-! ### Transport of morphisms along equalities of curves -/

section Transport

variable {V₁ V₂ V₁' V₂' : WeierstrassCurve.Affine K}

/-- Zero morphisms between equal pairs of curves are heterogeneously equal. -/
private theorem heq_zero (e₁ : V₁ = V₁') (e₂ : V₂ = V₂') :
    HEq (0 : Hom V₁ V₂) (0 : Hom V₁' V₂') := by
  subst e₁ e₂
  rfl

/-- The morphisms of heterogeneously equal isogenies are heterogeneously equal. -/
private theorem heq_ofIsogeny (e₁ : V₁ = V₁') (e₂ : V₂ = V₂') {φ : Isogeny V₁ V₂}
    {ψ : Isogeny V₁' V₂'} (h : HEq φ ψ) : HEq (ofIsogeny φ) (ofIsogeny ψ) := by
  subst e₁ e₂
  cases eq_of_heq h
  rfl

/-- Heterogeneously equal morphisms have equal degrees. -/
private theorem degree_eq_of_heq (e₁ : V₁ = V₁') (e₂ : V₂ = V₂') {f : Hom V₁ V₂}
    {f' : Hom V₁' V₂'} (h : HEq f f') : f.degree = f'.degree := by
  subst e₁ e₂
  cases eq_of_heq h
  rfl

/-- Heterogeneously equal morphisms have heterogeneously equal sums. -/
private theorem heq_add [V₂.IsElliptic] [V₂'.IsElliptic] (e₁ : V₁ = V₁') (e₂ : V₂ = V₂')
    {f g : Hom V₁ V₂} {f' g' : Hom V₁' V₂'} (hf : HEq f f') (hg : HEq g g') :
    HEq (f + g) (f' + g') := by
  subst e₁ e₂
  cases eq_of_heq hf
  cases eq_of_heq hg
  rfl

/-- Heterogeneously equal morphisms have heterogeneously equal duals. -/
private theorem heq_dual [V₁.IsElliptic] [V₂.IsElliptic] [V₁'.IsElliptic] [V₂'.IsElliptic]
    (e₁ : V₁ = V₁') (e₂ : V₂ = V₂') {f : Hom V₁ V₂} {f' : Hom V₁' V₂'} (h : HEq f f') :
    HEq f.dual f'.dual := by
  subst e₁ e₂
  cases eq_of_heq h
  rfl

end Transport

/-! ### Conjugation of morphisms -/

variable (W₁ W₂ W₃ : WeierstrassCurve F)

open scoped Classical in
/-- **Galois conjugation of a morphism** between base changes of curves defined over `F`: the
conjugate of a nonzero morphism is the morphism of the conjugate isogeny, and the zero morphism is
fixed. -/
noncomputable def galoisConj (f : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ : K ≃ₐ[F] K) :
    Hom (W₁⁄K).toAffine (W₂⁄K).toAffine :=
  if hf : f = 0 then 0 else ofIsogeny ((toIsogeny hf).galoisConj W₁ W₂ σ)

/-- Conjugation fixes the zero morphism. -/
@[simp]
theorem galoisConj_zero (σ : K ≃ₐ[F] K) :
    (0 : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine).galoisConj W₁ W₂ σ = 0 := by
  classical
  simp [galoisConj]

/-- Conjugation of nonzero morphisms is conjugation of isogenies. -/
@[simp]
theorem galoisConj_ofIsogeny (φ : Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ : K ≃ₐ[F] K) :
    (ofIsogeny φ).galoisConj W₁ W₂ σ = ofIsogeny (φ.galoisConj W₁ W₂ σ) := by
  classical
  simp [galoisConj]

/-- Conjugation by the identity fixes every morphism. -/
@[simp]
theorem galoisConj_one (f : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine) : f.galoisConj W₁ W₂ 1 = f := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩ <;> simp

/-- Successive conjugations multiply their automorphisms. -/
@[simp]
theorem galoisConj_galoisConj (f : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ τ : K ≃ₐ[F] K) :
    (f.galoisConj W₁ W₂ τ).galoisConj W₁ W₂ σ = f.galoisConj W₁ W₂ (σ * τ) := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩ <;> simp

/-- Conjugation by `σ⁻¹` undoes conjugation by `σ`. -/
theorem galoisConj_inv_galoisConj (f : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ : K ≃ₐ[F] K) :
    (f.galoisConj W₁ W₂ σ).galoisConj W₁ W₂ σ⁻¹ = f := by
  rw [galoisConj_galoisConj, inv_mul_cancel, galoisConj_one]

/-- Conjugation by `σ` undoes conjugation by `σ⁻¹`. -/
theorem galoisConj_galoisConj_inv (f : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ : K ≃ₐ[F] K) :
    (f.galoisConj W₁ W₂ σ⁻¹).galoisConj W₁ W₂ σ = f := by
  rw [galoisConj_galoisConj, mul_inv_cancel, galoisConj_one]

/-- Conjugation by a fixed automorphism is injective. -/
theorem galoisConj_injective (σ : K ≃ₐ[F] K) :
    Function.Injective fun f : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine ↦ f.galoisConj W₁ W₂ σ :=
  Function.LeftInverse.injective (g := fun f ↦ f.galoisConj W₁ W₂ σ⁻¹)
    fun f ↦ galoisConj_inv_galoisConj W₁ W₂ f σ

/-- A conjugate vanishes exactly when the morphism does. -/
@[simp]
theorem galoisConj_eq_zero_iff {f : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine} {σ : K ≃ₐ[F] K} :
    f.galoisConj W₁ W₂ σ = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ galoisConj_injective W₁ W₂ σ (h.trans (galoisConj_zero W₁ W₂ σ).symm), ?_⟩
  rintro rfl
  exact galoisConj_zero W₁ W₂ σ

/-- Conjugation fixes identity morphisms. -/
@[simp]
theorem galoisConj_id (σ : K ≃ₐ[F] K) :
    (id (W₁⁄K).toAffine).galoisConj W₁ W₁ σ = id (W₁⁄K).toAffine := by
  rw [id_def, galoisConj_ofIsogeny, Isogeny.galoisConj_id]

/-- **Conjugation respects composition.** -/
@[simp]
theorem galoisConj_comp (g : Hom (W₂⁄K).toAffine (W₃⁄K).toAffine)
    (f : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ : K ≃ₐ[F] K) :
    (g.comp f).galoisConj W₁ W₃ σ = (g.galoisConj W₂ W₃ σ).comp (f.galoisConj W₁ W₂ σ) := by
  rcases eq_zero_or_exists_ofIsogeny g with rfl | ⟨ψ, rfl⟩
  · simp only [zero_comp, galoisConj_zero]
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · simp only [comp_zero, galoisConj_zero]
  simp only [ofIsogeny_comp_ofIsogeny, galoisConj_ofIsogeny, Isogeny.galoisConj_comp]

/-- **Conjugation by `σ` is base change along `σ`.** The base change of `Wᵢ⁄K` along `σ` is `Wᵢ⁄K`
only propositionally (`WeierstrassCurve.Affine.map_baseChange`), so the two morphisms are
heterogeneously equal. -/
theorem heq_map_galoisConj (f : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ : K ≃ₐ[F] K) :
    HEq (f.map (σ.toAlgHom : K →+* K)) (f.galoisConj W₁ W₂ σ) := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · rw [zero_map, galoisConj_zero]
    exact heq_zero (Affine.map_baseChange W₁.toAffine σ.toAlgHom)
      (Affine.map_baseChange W₂.toAffine σ.toAlgHom)
  · rw [ofIsogeny_map, galoisConj_ofIsogeny]
    exact heq_ofIsogeny (Affine.map_baseChange W₁.toAffine σ.toAlgHom)
      (Affine.map_baseChange W₂.toAffine σ.toAlgHom) (Isogeny.heq_map_galoisConj W₁ W₂ φ σ)

/-- **Conjugation preserves the degree.** -/
@[simp]
theorem degree_galoisConj (f : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ : K ≃ₐ[F] K) :
    (f.galoisConj W₁ W₂ σ).degree = f.degree :=
  (degree_eq_of_heq (Affine.map_baseChange W₁.toAffine σ.toAlgHom)
    (Affine.map_baseChange W₂.toAffine σ.toAlgHom) (heq_map_galoisConj W₁ W₂ f σ)).symm.trans
      (degree_map f _)

/-- **Morphisms defined over the ground field are fixed by conjugation.** -/
@[simp]
theorem galoisConj_map_algebraMap (g : Hom W₁.toAffine W₂.toAffine) (σ : K ≃ₐ[F] K) :
    (g.map (algebraMap F K)).galoisConj W₁ W₂ σ = g.map (algebraMap F K) := by
  -- `g.map (algebraMap F K)` is typed over `Wᵢ.map (algebraMap F K)`, which is `Wᵢ⁄K` only by
  -- unfolding `WeierstrassCurve.baseChange`; `rw` does not see through this, so the lemmas on
  -- `galoisConj` are applied by `exact`
  rcases eq_zero_or_exists_ofIsogeny g with rfl | ⟨ψ, rfl⟩
  · rw [zero_map]
    exact galoisConj_zero W₁ W₂ σ
  · rw [ofIsogeny_map]
    exact (galoisConj_ofIsogeny W₁ W₂ _ σ).trans
      (congrArg ofIsogeny (Isogeny.galoisConj_map_algebraMap W₁ W₂ ψ σ))

section Elliptic

variable [W₂.IsElliptic]

/-- **Conjugation is additive.** -/
@[simp]
theorem galoisConj_add (f g : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ : K ≃ₐ[F] K) :
    (f + g).galoisConj W₁ W₂ σ = f.galoisConj W₁ W₂ σ + g.galoisConj W₁ W₂ σ := by
  have h := heq_map_galoisConj W₁ W₂ (f + g) σ
  rw [map_add] at h
  exact eq_of_heq (h.symm.trans (heq_add (Affine.map_baseChange W₁.toAffine σ.toAlgHom)
    (Affine.map_baseChange W₂.toAffine σ.toAlgHom) (heq_map_galoisConj W₁ W₂ f σ)
    (heq_map_galoisConj W₁ W₂ g σ)))

/-- Conjugation by `σ`, as an additive map. -/
noncomputable def galoisConjAddHom (σ : K ≃ₐ[F] K) :
    Hom (W₁⁄K).toAffine (W₂⁄K).toAffine →+ Hom (W₁⁄K).toAffine (W₂⁄K).toAffine where
  toFun f := f.galoisConj W₁ W₂ σ
  map_zero' := galoisConj_zero W₁ W₂ σ
  map_add' f g := galoisConj_add W₁ W₂ f g σ

@[simp]
theorem galoisConjAddHom_apply (σ : K ≃ₐ[F] K) (f : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine) :
    galoisConjAddHom W₁ W₂ σ f = f.galoisConj W₁ W₂ σ :=
  (rfl)

/-- Conjugation commutes with negation. -/
@[simp]
theorem galoisConj_neg (f : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ : K ≃ₐ[F] K) :
    (-f).galoisConj W₁ W₂ σ = -f.galoisConj W₁ W₂ σ :=
  (galoisConjAddHom W₁ W₂ σ).map_neg f

/-- Conjugation commutes with subtraction. -/
@[simp]
theorem galoisConj_sub (f g : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ : K ≃ₐ[F] K) :
    (f - g).galoisConj W₁ W₂ σ = f.galoisConj W₁ W₂ σ - g.galoisConj W₁ W₂ σ :=
  (galoisConjAddHom W₁ W₂ σ).map_sub f g

/-- Conjugation commutes with integer multiples. -/
@[simp]
theorem galoisConj_zsmul (n : ℤ) (f : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ : K ≃ₐ[F] K) :
    (n • f).galoisConj W₁ W₂ σ = n • f.galoisConj W₁ W₂ σ :=
  (galoisConjAddHom W₁ W₂ σ).map_zsmul n f

/-- Conjugation commutes with natural multiples. -/
@[simp]
theorem galoisConj_nsmul (n : ℕ) (f : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ : K ≃ₐ[F] K) :
    (n • f).galoisConj W₁ W₂ σ = n • f.galoisConj W₁ W₂ σ :=
  (galoisConjAddHom W₁ W₂ σ).map_nsmul n f

variable [W₁.IsElliptic]

/-- **Conjugation commutes with the dual.** -/
@[simp]
theorem dual_galoisConj (f : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine) (σ : K ≃ₐ[F] K) :
    (f.galoisConj W₁ W₂ σ).dual = f.dual.galoisConj W₂ W₁ σ := by
  have h := heq_map_galoisConj W₂ W₁ f.dual σ
  rw [dual_map] at h
  exact eq_of_heq ((heq_dual (Affine.map_baseChange W₁.toAffine σ.toAlgHom)
    (Affine.map_baseChange W₂.toAffine σ.toAlgHom) (heq_map_galoisConj W₁ W₂ f σ)).symm.trans h)

section DifferentialScalar

variable {E₁ E₂ : WeierstrassCurve F} [E₁.IsElliptic] [E₂.IsElliptic]

/-- **Conjugation acts on the differential scalar through the automorphism**: `[f^σ] = σ([f])`
(compare Silverman, *Advanced Topics*, II.2.2(a)). -/
@[simp]
theorem differentialScalar_galoisConj (f : Hom (E₁⁄K).toAffine (E₂⁄K).toAffine)
    (σ : K ≃ₐ[F] K) :
    (f.galoisConj E₁ E₂ σ).differentialScalar = σ f.differentialScalar := by
  apply smul_left_injective K (invariantDifferential_ne_zero (E₁⁄K).toAffine)
  dsimp only
  rw [← pullbackDifferential_invariantDifferential_eq_differentialScalar_smul]
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · simp
  rw [galoisConj_ofIsogeny, pullbackDifferential_ofIsogeny]
  refine Isogeny.pullbackDifferential_galoisConj_invariantDifferential_eq_smul E₁ E₂ φ σ ?_
  rw [← pullbackDifferential_ofIsogeny,
    pullbackDifferential_invariantDifferential_eq_differentialScalar_smul]

/-- In characteristic zero a morphism is fixed by `σ` exactly when its differential scalar is. -/
theorem galoisConj_eq_self_iff [CharZero F]
    {f : Hom (E₁⁄K).toAffine (E₂⁄K).toAffine} {σ : K ≃ₐ[F] K} :
    f.galoisConj E₁ E₂ σ = f ↔ σ f.differentialScalar = f.differentialScalar := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  rw [← (differentialScalar_injective (W₁ := (E₁⁄K).toAffine)
      (W₂ := (E₂⁄K).toAffine)).eq_iff, differentialScalar_galoisConj]

end DifferentialScalar

/-- **The conjugate of `f` by `σ` sends `σ(P)` to `σ(f P)`**: conjugation intertwines the actions
on points with the action of `σ` on coordinates. -/
theorem pointMap_galoisConj [DecidableEq K] (f : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine)
    (σ : K ≃ₐ[F] K) (P : (W₁⁄K).toAffine.Point) :
    (f.galoisConj W₁ W₂ σ).pointMap (Point.map σ.toAlgHom P) =
      Point.map σ.toAlgHom (f.pointMap P) :=
  pointMap_map_of_heq_map σ.toAlgHom (heq_map_galoisConj W₁ W₂ f σ) P

end Elliptic

/-! ### The action on the endomorphism ring -/

section Action

variable (W : WeierstrassCurve F) [W.IsElliptic]

/-- Conjugation fixes the unit of the endomorphism ring. -/
theorem one_galoisConj (σ : K ≃ₐ[F] K) :
    (1 : Hom (W⁄K).toAffine (W⁄K).toAffine).galoisConj W W σ = 1 := by
  rw [one_def, galoisConj_id]

/-- Conjugation is multiplicative on endomorphisms. -/
theorem galoisConj_mul (f g : Hom (W⁄K).toAffine (W⁄K).toAffine) (σ : K ≃ₐ[F] K) :
    (f * g).galoisConj W W σ = f.galoisConj W W σ * g.galoisConj W W σ := by
  rw [mul_def, galoisConj_comp, mul_def]

variable (K) in
/-- **The Galois action on the endomorphism ring** of `W⁄K`: an `F`-automorphism `σ` of `K` acts by
the ring automorphism `f ↦ f.galoisConj W W σ`. -/
noncomputable def galoisAction :
    (K ≃ₐ[F] K) →* RingAut (Hom (W⁄K).toAffine (W⁄K).toAffine) where
  toFun σ :=
    { toFun f := f.galoisConj W W σ
      invFun f := f.galoisConj W W σ⁻¹
      left_inv f := galoisConj_inv_galoisConj W W f σ
      right_inv f := galoisConj_galoisConj_inv W W f σ
      map_mul' f g := galoisConj_mul W f g σ
      map_add' f g := galoisConj_add W W f g σ }
  map_one' := RingEquiv.ext fun f ↦ galoisConj_one W W f
  map_mul' σ τ := RingEquiv.ext fun f ↦ (galoisConj_galoisConj W W f σ τ).symm

/-- The Galois action is conjugation. -/
@[simp]
theorem galoisAction_apply (σ : K ≃ₐ[F] K) (f : Hom (W⁄K).toAffine (W⁄K).toAffine) :
    galoisAction K W σ f = f.galoisConj W W σ :=
  (rfl)

/-- Conjugation preserves powers of endomorphisms. -/
@[simp]
theorem galoisConj_pow (f : Hom (W⁄K).toAffine (W⁄K).toAffine) (n : ℕ) (σ : K ≃ₐ[F] K) :
    (f ^ n).galoisConj W W σ = f.galoisConj W W σ ^ n := by
  simp only [← galoisAction_apply, _root_.map_pow]

/-- An automorphism acts trivially on the endomorphism ring exactly when it fixes every
endomorphism. -/
theorem mem_ker_galoisAction {σ : K ≃ₐ[F] K} :
    σ ∈ (galoisAction K W).ker ↔
      ∀ f : Hom (W⁄K).toAffine (W⁄K).toAffine, f.galoisConj W W σ = f := by
  simp only [MonoidHom.mem_ker, RingEquiv.ext_iff, galoisAction_apply, RingAut.one_apply]

end Action

end TauCeti.Isogeny.Hom

end
