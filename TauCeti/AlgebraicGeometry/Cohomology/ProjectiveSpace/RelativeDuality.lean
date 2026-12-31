/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Transpose
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Duality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections.BaseLinear

/-!
# Relative Serre duality for projective space over an affine base

Let `M` be a free module of rank `r = n + 2` over a commutative ring `R`, and let
`p : Proj (Sym M) ⟶ Spec R` be the projective space of rank-one quotients of `M`. For `a ≥ 0` and
`a + m = -r`, the multiplication `𝒪(a) ⊗ 𝒪(m) ⟶ 𝒪(a + m)` transposes to a morphism of sheaves on
`Spec R`,

`R^{r-1} p_* 𝒪(m) ⟶ (p_* 𝒪(a))ᵛ ⊗ R^{r-1} p_* 𝒪(-r)`,

and this file proves that it is an isomorphism. The morphism is
`AlgebraicGeometry.Scheme.Hom.higherDirectImageTranspose`, which does not depend on a basis of `M`.
A basis enters only in the proof. Rank one, where `p` is an isomorphism, is excluded.

In `Module.Basis.isIso_higherDirectImageTranspose_evaluationPairing`, `𝒪(a)` and `𝒪(m)` may be
replaced by isomorphic sheaves `Q` and `A`, the multiplication by any isomorphism `Q ⊗ A ≅ L`, and
`p_* 𝒪(a)` by any finite locally free sheaf isomorphic to `p_* Q`. This is the form in which the
statement applies to the restriction of a projective bundle to an affine open subset of its base
over which the bundle is free.

For the twisting sheaves themselves, the finite locally free sheaf in these statements may be
`p_* 𝒪(a)` itself, by `Module.Basis.isFiniteLocallyFree_pushforward_twistingSheaf` in
`Cohomology/ProjectiveSpace/Pushforward.lean`.

## Main declarations

* `Module.Basis.isIso_higherDirectImageTranspose_evaluationPairing`: the duality
  morphism is an isomorphism.
* `Module.Basis.relativeSerreDualityIso`: the isomorphism for the twisting sheaves.
* `Module.Basis.relativeSerreDualityIso_hom`: its forward map is the duality morphism.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique* III₁, Publ. Math. IHÉS 11
  (1961), Remarque 2.1.16 (ii). There the base is arbitrary, and the pairing is the cup product
  with values in `R^{r-1} p_* ω ≅ 𝒪` for `ω = p^*(det M)(-r)`. Here `R^{r-1} p_* 𝒪(-r)` is not
  identified with `(det M)ᵛ`, and the morphism is not compared with the transpose of the cup
  product.
* [Stacks, Lemma 30.8.4, Tag 01XX](https://stacks.math.columbia.edu/tag/01XX).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules TauCeti.SymmetricAlgebra
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M]

local notation "𝒜" => homogeneousSubmodule R M
local notation "𝒪" => Proj.twistingSheaf (homogeneousSubmodule R M)

/-- The multiplication isomorphisms `𝒪(i) ⊗ 𝒪(j) ≅ 𝒪(i + j)` on `Proj (Sym M)`. -/
local notation "mulIso" => Proj.twistingSheaf.tensorObjIso (_root_.SymmetricAlgebra.ι R M)
  (ι_mem_homogeneousSubmodule R M) (iSup_basicOpen_ι_eq_top R M id (by simp))

namespace Module.Basis

variable {κ : Type*} [Fintype κ] {n : ℕ} (b : Module.Basis κ R M)

include b

/-- The case of the twisting sheaves, with the multiplication `𝒪(a) ⊗ 𝒪(m) ⟶ 𝒪(m + a)` that
first exchanges the factors, as in `cohomologyMul`. -/
private theorem isIso_higherDirectImageTranspose_twistingSheaf (hn : Fintype.card κ = n + 2)
    {a : ℕ} {m : ℤ} (hm : (a : ℤ) = -m - Fintype.card κ)
    (T : FiniteLocallyFreeSheaf (Spec (.of R)))
    (t : T.obj ⟶ (Scheme.Modules.pushforward (Proj 𝒜 ↘ Spec (.of R))).obj (𝒪 a)) [IsIso t] :
    IsIso ((Proj 𝒜 ↘ Spec (.of R)).higherDirectImageTranspose T
      ((pullbackCompιIso (Proj 𝒜 ↘ Spec (.of R))).hom.app T ▷ 𝒪 m ≫
        (Proj 𝒜 ↘ Spec (.of R)).evaluationPairing t
          ((β_ (𝒪 a) (𝒪 m)).hom ≫ (mulIso m a).hom)) (n + 1)) := by
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have := Module.Finite.of_basis b
  let s := b.symmetricAlgebraHomogeneous a
  -- the explicit type of `e` keeps the kernel check of this proof within its limit
  let e : 𝒜 a ≃ₗ[R] Γ(𝒪 a, ⊤) := Proj.linearEquivTwistingSheafTop
    (Proj.over_eq_toSpecCoeff_homogeneousSubmodule R M) (bijective_toTwistingSheaf_top a b)
  let s' := s.map e
  -- Inserting the section `s' i` on the left of `𝒪(m)` and then exchanging the factors is
  -- inserting it on the right, which is multiplication by the form `s i`.
  have h (i) : (λ_ (𝒪 m)).inv ≫ (𝒪 a).unitHomEquivTop.symm (s' i) ▷ 𝒪 m ≫
      (β_ (𝒪 a) (𝒪 m)).hom ≫ (mulIso m a).hom =
        Proj.twistingSheaf.mulSection m (Proj.toTwistingSheaf 𝒜 rfl ⊤ (s i)) :=
    calc
      _ = (λ_ (𝒪 m)).inv ≫ (β_ (𝟙_ (Proj 𝒜).Modules) (𝒪 m)).hom ≫
          𝒪 m ◁ (𝒪 a).unitHomEquivTop.symm (s' i) ≫ (mulIso m a).hom :=
        congrArg (_ ≫ ·) (BraidedCategory.braiding_naturality_left_assoc _ _ _)
      _ = (ρ_ (𝒪 m)).inv ≫ 𝒪 m ◁ (𝒪 a).unitHomEquivTop.symm (s' i) ≫ (mulIso m a).hom :=
        leftUnitor_inv_braiding_assoc _ _
      _ = Scheme.Modules.tensorWithSection (𝒪 m) (s' i) ≫ (mulIso m a).hom := by
        rw [Scheme.Modules.tensorWithSection_def, Category.assoc]
      _ = Proj.twistingSheaf.mulSection m (s' i) :=
        Proj.twistingSheaf.tensorWithSection_comp_tensorObjIso_hom _ _ _ m (s' i)
      _ = _ := by
        rw [Module.Basis.map_apply, Proj.linearEquivTwistingSheafTop_apply]
  rw [isIso_higherDirectImageTranspose_evaluationPairing_iff _ _ _ s']
  -- In the basis `s`, this is the perfect pairing of forms with the top cohomology.
  convert (s.constr R (M' := Cohomology (𝒪 (m + a)) (n + 1))).symm.bijective.comp
    (b.bijective_cohomologyMul_flip hn hm) using 1
  funext x i
  rw [h, Function.comp_apply, Module.Basis.constr_symm_apply, LinearMap.flip_apply,
    cohomologyMul_apply_apply]

/-- **Relative Serre duality for projective space over an affine base.** Let `M` be free of rank
`r = n + 2` over `R` and `p : Proj (Sym M) ⟶ Spec R`. Let `Q ≅ 𝒪(a)` with `a ≥ 0`, let
`A ≅ 𝒪(-a - r)`, let `μ : Q ⊗ A ≅ L`, and let `T` be a finite locally free sheaf with an
isomorphism `t : T ⟶ p_* Q`. Then the transpose `R^{r-1} p_* A ⟶ Tᵛ ⊗ R^{r-1} p_* L` of `μ` is
an isomorphism. -/
theorem isIso_higherDirectImageTranspose_evaluationPairing (hn : Fintype.card κ = n + 2) {a : ℕ}
    {m : ℤ} (hm : (a : ℤ) = -m - Fintype.card κ) (T : FiniteLocallyFreeSheaf (Spec (.of R)))
    {A Q L : (Proj 𝒜).Modules} (eQ : Q ≅ 𝒪 a) (eA : A ≅ 𝒪 m) (μ : Q ⊗ A ≅ L)
    (t : T.obj ⟶ (Scheme.Modules.pushforward (Proj 𝒜 ↘ Spec (.of R))).obj Q) [IsIso t] :
    IsIso ((Proj 𝒜 ↘ Spec (.of R)).higherDirectImageTranspose T
      ((pullbackCompιIso (Proj 𝒜 ↘ Spec (.of R))).hom.app T ▷ A ≫
        (Proj 𝒜 ↘ Spec (.of R)).evaluationPairing t μ.hom) (n + 1)) := by
  let ν : 𝒪 a ⊗ 𝒪 m ≅ 𝒪 (m + a) := β_ _ _ ≪≫ mulIso m a
  let θ : 𝒪 (m + a) ≅ L := ν.symm ≪≫ (eQ.symm ⊗ᵢ eA.symm) ≪≫ μ
  let t' := t ≫ (Scheme.Modules.pushforward (Proj 𝒜 ↘ Spec (.of R))).map eQ.hom
  have h₀ : (Proj 𝒜 ↘ Spec (.of R)).evaluationPairing t μ.hom =
      _ ◁ eA.hom ≫ (Proj 𝒜 ↘ Spec (.of R)).evaluationPairing t' ν.hom ≫ θ.hom := by
    rw [Scheme.Hom.evaluationPairing_comp_map, ← Scheme.Hom.evaluationPairing_naturality]
    simp [θ, MonoidalCategory.tensorHom_def]
  have h : (pullbackCompιIso (Proj 𝒜 ↘ Spec (.of R))).hom.app T ▷ A ≫
      (Proj 𝒜 ↘ Spec (.of R)).evaluationPairing t μ.hom =
        ((pullback (Proj 𝒜 ↘ Spec (.of R))).obj T).obj ◁ eA.hom ≫
          ((pullbackCompιIso (Proj 𝒜 ↘ Spec (.of R))).hom.app T ▷ 𝒪 m ≫
            (Proj 𝒜 ↘ Spec (.of R)).evaluationPairing t' ν.hom) ≫ θ.hom := by
    simp only [h₀, Category.assoc, whisker_exchange_assoc, Functor.comp_obj, ObjectProperty.ι_obj]
  have := b.isIso_higherDirectImageTranspose_twistingSheaf hn hm T t'
  rw [h, Scheme.Hom.higherDirectImageTranspose_naturality]
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' this inferInstance)

/-- **Relative Serre duality** for the twisting sheaves of `p : Proj (Sym M) ⟶ Spec R`, with `M`
free of rank `r = n + 2`: for `a ≥ 0`, `a + m = -r` and a finite locally free sheaf `T ≅ p_* 𝒪(a)`,
the isomorphism `R^{r-1} p_* 𝒪(m) ≅ Tᵛ ⊗ R^{r-1} p_* 𝒪(a + m)` given by the multiplication
`𝒪(a) ⊗ 𝒪(m) ≅ 𝒪(a + m)`. -/
def relativeSerreDualityIso (hn : Fintype.card κ = n + 2) {a : ℕ} {m : ℤ}
    (hm : (a : ℤ) = -m - Fintype.card κ) (T : FiniteLocallyFreeSheaf (Spec (.of R)))
    (t : T.obj ≅ (Scheme.Modules.pushforward (Proj 𝒜 ↘ Spec (.of R))).obj (𝒪 a)) :
    ((Proj 𝒜 ↘ Spec (.of R)).higherDirectImage (n + 1)).obj (𝒪 m) ≅
      (dual T).obj ⊗ ((Proj 𝒜 ↘ Spec (.of R)).higherDirectImage (n + 1)).obj (𝒪 (a + m)) :=
  have := b.isIso_higherDirectImageTranspose_evaluationPairing hn hm T (.refl _) (.refl _)
    (mulIso a m) t.hom
  asIso ((Proj 𝒜 ↘ Spec (.of R)).higherDirectImageTranspose T
    ((pullbackCompιIso (Proj 𝒜 ↘ Spec (.of R))).hom.app T ▷ 𝒪 m ≫
      (Proj 𝒜 ↘ Spec (.of R)).evaluationPairing t.hom (mulIso a m).hom) (n + 1))

/-- The forward map of `relativeSerreDualityIso` is the transpose of the multiplication
`𝒪(a) ⊗ 𝒪(m) ≅ 𝒪(a + m)`. In particular it does not depend on the basis `b`. -/
@[simp]
theorem relativeSerreDualityIso_hom (hn : Fintype.card κ = n + 2) {a : ℕ} {m : ℤ}
    (hm : (a : ℤ) = -m - Fintype.card κ) (T : FiniteLocallyFreeSheaf (Spec (.of R)))
    (t : T.obj ≅ (Scheme.Modules.pushforward (Proj 𝒜 ↘ Spec (.of R))).obj (𝒪 a)) :
    (b.relativeSerreDualityIso hn hm T t).hom =
      (Proj 𝒜 ↘ Spec (.of R)).higherDirectImageTranspose T
        ((pullbackCompιIso (Proj 𝒜 ↘ Spec (.of R))).hom.app T ▷ 𝒪 m ≫
          (Proj 𝒜 ↘ Spec (.of R)).evaluationPairing t.hom (mulIso a m).hom) (n + 1) :=
  (rfl)

end Module.Basis
