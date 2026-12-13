/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.Geometry.Toric.Algebraic.Fan.Divisor.Sheaf
public import TauCeti.Geometry.Toric.Algebraic.Regular
import TauCeti.AlgebraicGeometry.Modules.Sections

/-!
# Line-bundle structure of Cartier invariant divisors on toric schemes

For an invariant divisor `D = ∑ a_ρ D_ρ` on a fan `Φ`, every local Cartier character `m_σ : M`
with `m_σ(v_ρ) = -a_ρ` for all rays `ρ ≤ σ` trivializes `S_σ(D)` over `R[P_σ]` via
`TauCeti.Toric.Fan.coneDivisorSectionsCartierEquiv`. On overlaps `σ ⊓ τ`, two frames `m_σ` and
`m_τ` differ by the unit `χ^{m_σ - m_τ}` in `R[(σ ⊓ τ)ᵛ]`.

This file promotes those frames to the glued sheaf `O(D) = Φ.divisorSheaf R a`: transition units
and their cocycle law, chart trivializations `𝒪_{U_σ} ≅ O(D)|_{U_σ}` and overlap transition
automorphisms, invertibility for locally Cartier divisors (in particular over regular fans), and
global triviality when a single character gives the frame on every chart, including `D = 0`.

## References

* D. Cox, J. Little and H. Schenck, *Toric Varieties*, Proposition 4.2.6, Theorem 4.2.8 and §6.0.
* W. Fulton, *Introduction to Toric Varieties*, §§3.3–3.4.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory AddMonoidAlgebra

open scoped AlgebraMonoidAlgebra Pointwise

namespace TauCeti.Toric.Fan

universe u

section TransitionUnits

variable {R S : Type*} [CommSemiring R] [CommSemiring S] {N V : Type*} [AddCommGroup N]
  [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Φ : Fan i}

/-- The overlap transition unit `χ^{m - n}` in `R[(σ ⊓ τ)ᵛ]ˣ` relating a Cartier frame `m` on `σ`
to a Cartier frame `n` on `τ`. -/
def cartierTransitionUnit (R : Type*) [CommSemiring R] {σ τ : Φ.cones} {a : Φ.Ray → ℤ}
    {m n : N →+ ℤ} (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ) :
    (affineChartRing R Φ.lattice (σ ⊓ τ).val)ˣ :=
  Units.mkOfMulEqOne (single ⟨m - n, sub_mem_dualSemigroup_inf hm hn⟩ 1)
    (single ⟨n - m, inf_comm τ σ ▸ sub_mem_dualSemigroup_inf hn hm⟩ 1) (by
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
      have h0 : (⟨m - n, sub_mem_dualSemigroup_inf hm hn⟩ :
          dualSemigroup Φ.lattice (σ ⊓ τ).val) +
          ⟨n - m, inf_comm τ σ ▸ sub_mem_dualSemigroup_inf hn hm⟩ = 0 := by ext x; simp
      rw [h0, ← AddMonoidAlgebra.one_def])

/-- The underlying monomial of `cartierTransitionUnit`. -/
@[simp]
theorem cartierTransitionUnit_val {σ τ : Φ.cones} {a : Φ.Ray → ℤ} {m n : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ) :
    ((cartierTransitionUnit R hm hn : affineChartRing R Φ.lattice (σ ⊓ τ).val)) =
      single ⟨m - n, sub_mem_dualSemigroup_inf hm hn⟩ 1 := (rfl)

/-- The underlying monomial of the inverse of `cartierTransitionUnit`. -/
@[simp]
theorem cartierTransitionUnit_inv_val {σ τ : Φ.cones} {a : Φ.Ray → ℤ} {m n : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ) :
    (((cartierTransitionUnit R hm hn)⁻¹ : (affineChartRing R Φ.lattice (σ ⊓ τ).val)ˣ) :
        affineChartRing R Φ.lattice (σ ⊓ τ).val) =
      single ⟨n - m, inf_comm τ σ ▸ sub_mem_dualSemigroup_inf hn hm⟩ 1 := (rfl)

/-- Comparing a Cartier frame with itself yields the identity transition unit. -/
@[simp]
theorem cartierTransitionUnit_self {σ : Φ.cones} {a : Φ.Ray → ℤ} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) :
    cartierTransitionUnit R hm hm = 1 := by
  ext1
  have h0 : (⟨m - m, sub_mem_dualSemigroup_inf hm hm⟩ :
      dualSemigroup Φ.lattice (σ ⊓ σ).val) = 0 := by ext x; simp
  simp only [Units.val_one, cartierTransitionUnit_val]
  rw [h0, ← AddMonoidAlgebra.one_def]

/-- Change of coefficient rings carries `cartierTransitionUnit R` to `cartierTransitionUnit S`. -/
theorem mapRingHom_cartierTransitionUnit (φ : R →+* S) {σ τ : Φ.cones} {a : Φ.Ray → ℤ}
    {m n : N →+ ℤ} (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ) :
    Units.map (AddMonoidAlgebra.mapRingHom (dualSemigroup Φ.lattice (σ ⊓ τ).val) φ).toMonoidHom
        (cartierTransitionUnit R hm hn) =
      cartierTransitionUnit S hm hn := by
  ext1; simp [AddMonoidAlgebra.mapRingHom_single]

end TransitionUnits

section OverlapAlgebra

variable (R : Type u) [CommRing R] {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- **Triple-overlap cocycle identity**: on any cone `δ` contained in the pairwise overlaps of
`σ`, `τ`, `υ`, the transition units satisfy `g_{στ} * g_{τυ} = g_{συ}`. -/
theorem cartierTransitionUnit_mul_cocycle {σ τ υ δ : Φ.cones} {a : Φ.Ray → ℤ} {m n k : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ)
    (hk : ∀ ρ : Φ.Ray, ρ.toCone ≤ υ → k ρ.primitiveGenerator = -a ρ)
    (hστ : δ ≤ σ ⊓ τ) (hτυ : δ ≤ τ ⊓ υ) :
    Units.map (chartRestrictRingHom R hστ).hom.toMonoidHom (cartierTransitionUnit R hm hn) *
        Units.map (chartRestrictRingHom R hτυ).hom.toMonoidHom (cartierTransitionUnit R hn hk) =
      Units.map (chartRestrictRingHom R
          (le_inf (hστ.trans inf_le_left) (hτυ.trans inf_le_right))).hom.toMonoidHom
        (cartierTransitionUnit R hm hk) := by
  ext1
  apply AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
  simp only [Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  change AddMonoidAlgebra.mapDomainRingHom R (dualSemigroup Φ.lattice δ.val).subtype (_ * _) =
    AddMonoidAlgebra.mapDomainRingHom R (dualSemigroup Φ.lattice δ.val).subtype _
  rw [map_mul, mapDomain_chartRestrictRingHom, mapDomain_chartRestrictRingHom,
    mapDomain_chartRestrictRingHom]
  simp only [AddMonoidAlgebra.mapDomainRingHom_apply, cartierTransitionUnit_val,
    AddMonoidAlgebra.mapDomain_single, AddSubmonoid.subtype_apply,
    AddMonoidAlgebra.single_mul_single, mul_one, sub_add_sub_cancel]

/-- On an overlap cone `δ ≤ σ ⊓ τ`, passing between restricted Cartier frames multiplies by the
transition unit `χ^{m - n}`. -/
theorem coneDivisorSectionsCartierEquiv_symm_restrict_cartierEquiv {σ τ δ : Φ.cones}
    {a : Φ.Ray → ℤ} {m n : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ)
    (hδ : δ ≤ σ ⊓ τ) (x : affineChartRing R Φ.lattice σ.val) :
    (coneDivisorSectionsCartierEquiv (R := R)
        (fun ρ hρ ↦ hn ρ (hρ.trans (hδ.trans inf_le_right)))).symm
        (Φ.coneDivisorSectionsRestrict (hδ.trans inf_le_left) a
          (coneDivisorSectionsCartierEquiv (R := R) hm x)) =
      (chartRestrictRingHom R (hδ.trans inf_le_left)).hom x *
        (chartRestrictRingHom R hδ).hom
          (cartierTransitionUnit R hm hn : affineChartRing R Φ.lattice (σ ⊓ τ).val) := by
  apply AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
  change _ = AddMonoidAlgebra.mapDomainRingHom R (dualSemigroup Φ.lattice δ.val).subtype (_ * _)
  rw [map_mul, mapDomain_chartRestrictRingHom, mapDomain_chartRestrictRingHom]
  simp only [mapDomain_coneDivisorSectionsCartierEquiv_symm, coe_coneDivisorSectionsRestrict,
    coe_coneDivisorSectionsCartierEquiv, AddMonoidAlgebra.mapDomainRingHom_apply,
    cartierTransitionUnit_val, AddMonoidAlgebra.mapDomain_single, AddSubmonoid.subtype_apply,
    mul_assoc,
    AddMonoidAlgebra.single_mul_single, mul_one, sub_eq_add_neg]

end OverlapAlgebra

section Invertibility

variable (R : Type u) [CommRing R] {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

private def cartierFrameIso {σ : Φ.cones} {a : Φ.Ray → ℤ} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) :
    (𝟙_ (affineChart R Φ.lattice σ).Modules) ≅ tilde (Φ.coneDivisorSectionsModuleCat R σ a) :=
  tildeSelf.symm ≪≫ (tilde.functor _).mapIso
    (coneDivisorSectionsCartierEquiv (R := R) hm).toModuleIso

private theorem cartierFrameIso_hom_app_one {σ : Φ.cones} {a : Φ.Ray → ℤ} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (U : (affineChart R Φ.lattice σ).Opens) :
    (cartierFrameIso R hm).hom.app U (1 : Γ(affineChart R Φ.lattice σ, U)) =
      tilde.toOpen (Φ.coneDivisorSectionsModuleCat R σ a) U
        (coneDivisorSectionsCartierEquiv (R := R) hm 1) := by
  rw [← TauCeti.AlgebraicGeometry.tilde_toOpen_one
    (CommRingCat.of (affineChartRing R Φ.lattice σ.val)) U]
  exact TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen _ U 1

variable (Φ) in
/-- The trivialization `𝒪_{U_σ} ≅ O(D)|_{U_σ}` determined by a local Cartier frame `m` on `σ`. -/
def divisorSheafChartTrivialization {σ : Φ.cones} {a : Φ.Ray → ℤ} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) :
    (𝟙_ (affineChart R Φ.lattice σ).Modules) ≅
      (Φ.divisorSheaf R a).restrict (Φ.affineChartι R σ) :=
  cartierFrameIso R hm ≪≫ (Φ.restrictDivisorSheafIso R a σ).symm

/-- Reading a Cartier chart trivialization through `restrictDivisorSheafIso` gives the `tilde`
map of `coneDivisorSectionsCartierEquiv`. -/
@[simp]
theorem divisorSheafChartTrivialization_hom_comp_restrictDivisorSheafIso_hom {σ : Φ.cones}
    {a : Φ.Ray → ℤ} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) :
    (Φ.divisorSheafChartTrivialization R hm).hom ≫ (Φ.restrictDivisorSheafIso R a σ).hom =
      (tildeSelf (R := CommRingCat.of (affineChartRing R Φ.lattice σ.val))).inv ≫
        (tilde.functor _).map (coneDivisorSectionsCartierEquiv (R := R) hm).toModuleIso.hom := by
  change ((cartierFrameIso R hm).hom ≫ (Φ.restrictDivisorSheafIso R a σ).inv) ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ((tilde.functor _).mapIso_hom _).symm ▸ rfl

variable (Φ) in
/-- Restricting `divisorSheafChartTrivialization` along a face morphism `f : τ ⟶ σ` in the fan
diagram to `(Φ.divisorSheaf R a).restrict (Φ.affineChartι R τ)`. -/
def divisorSheafChartTrivializationRestrict {σ τ : Φ.cones} {a : Φ.Ray → ℤ} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) (f : τ ⟶ σ) :
    (𝟙_ (affineChart R Φ.lattice τ).Modules) ≅
      (Φ.divisorSheaf R a).restrict (Φ.affineChartι R τ) :=
  (Scheme.Modules.restrictUnitIso (Spec.map (chartRestrictRingHom R (leOfHom f)))).symm ≪≫
    (Scheme.Modules.restrictFunctor (Spec.map (chartRestrictRingHom R (leOfHom f)))).mapIso
      (Φ.divisorSheafChartTrivialization R hm) ≪≫
    ((Scheme.Modules.restrictFunctorComp (Spec.map (chartRestrictRingHom R (leOfHom f)))
      (Φ.affineChartι R σ)).app (Φ.divisorSheaf R a)).symm ≪≫
    (Scheme.Modules.restrictFunctorCongr
      (Φ.specMap_chartRestrictRingHom_comp_affineChartι R (leOfHom f))).app (Φ.divisorSheaf R a)

private theorem restrict_tildeCartier_eq {σ τ : Φ.cones} {a : Φ.Ray → ℤ} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) (f : τ ⟶ σ) :
    (Scheme.Modules.restrictUnitIso (Spec.map (chartRestrictRingHom R (leOfHom f)))).inv ≫
        (Scheme.Modules.restrictFunctor (Spec.map (chartRestrictRingHom R (leOfHom f)))).map
          (cartierFrameIso R hm).hom ≫
        ((Scheme.Modules.restrictAdjunction
          (Spec.map (chartRestrictRingHom R (leOfHom f)))).homEquiv _ _).symm
          (TauCeti.AlgebraicGeometry.tildeToPushforward (chartRestrictRingHom R (leOfHom f))
            (coneDivisorSectionsRestrictHom R (leOfHom f) a)) =
      (cartierFrameIso R (fun ρ hρ ↦ hm ρ (hρ.trans (leOfHom f)))).hom := by
  let g := Spec.map (chartRestrictRingHom R (leOfHom f))
  apply (Scheme.Modules.unitHomEquivTop _).injective
  -- The restricted tensor unit is computed as a sheaf of modules on the face chart.
  erw [← Category.assoc, Scheme.Modules.unitHomEquivTop_comp, Scheme.Modules.unitHomEquivTop_comp]
  have hunit : (Scheme.Modules.unitHomEquivTop _ (Scheme.Modules.restrictUnitIso g).inv) =
      (1 : Γ(affineChart R Φ.lattice σ, g ''ᵁ ⊤)) := by
    erw [Scheme.Modules.unitHomEquivTop_apply]
    exact map_one (g.appIso ⊤).inv.hom
  -- The restricted morphism evaluates as the original morphism over the image open.
  erw [hunit, cartierFrameIso_hom_app_one R hm (g ''ᵁ ⊤)]
  rw [TauCeti.AlgebraicGeometry.restrictAdjunction_symm_tildeToPushforward_app_toOpen,
    coneDivisorSectionsRestrictHom_cartierEquiv_one]
  erw [Scheme.Modules.unitHomEquivTop_apply]
  exact (cartierFrameIso_hom_app_one R _ ⊤).symm

/-- Restricting a chart trivialization from `σ` to a face `τ ≤ σ` gives the chart trivialization
on `τ` associated to the same character `m`. -/
theorem divisorSheafChartTrivializationRestrict_eq {σ τ : Φ.cones} {a : Φ.Ray → ℤ} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) (f : τ ⟶ σ) :
    Φ.divisorSheafChartTrivializationRestrict R hm f =
      Φ.divisorSheafChartTrivialization R (fun ρ hρ ↦ hm ρ (hρ.trans (leOfHom f))) := by
  ext1
  rw [← cancel_mono (Φ.restrictDivisorSheafIso R a τ).hom,
    Φ.divisorSheafChartTrivialization_hom_comp_restrictDivisorSheafIso_hom R]
  dsimp only [divisorSheafChartTrivializationRestrict, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc]
  rw [restrictDivisorSheafIso_comp_face R a f, Iso.inv_hom_id_assoc]
  -- The mapped chart isomorphism lives on the restriction of the structure sheaf.
  erw [Functor.mapIso_hom, ← Functor.map_comp_assoc,
    Φ.divisorSheafChartTrivialization_hom_comp_restrictDivisorSheafIso_hom R]
  exact restrict_tildeCartier_eq R hm f

/-- Over any cone `δ ≤ σ ⊓ τ`, passing between the restricted chart trivializations of frames `m`
on `σ` and `n` on `τ` acts by multiplication by the restricted `cartierTransitionUnit`. -/
theorem divisorSheafChartTrivializationRestrict_trans_symm {σ τ δ : Φ.cones} {a : Φ.Ray → ℤ}
    {m n : N →+ ℤ} (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ) (hδ : δ ≤ σ ⊓ τ) :
    (Φ.divisorSheafChartTrivializationRestrict R hm (homOfLE (hδ.trans inf_le_left))).hom ≫
        (Φ.divisorSheafChartTrivializationRestrict R hn (homOfLE (hδ.trans inf_le_right))).inv =
      (tilde.functor _).map
        (ModuleCat.ofHom (LinearMap.mulLeft (affineChartRing R Φ.lattice δ.val)
          ((chartRestrictRingHom R hδ).hom
            (cartierTransitionUnit R hm hn :
              affineChartRing R Φ.lattice (σ ⊓ τ).val)))) := by
  rw [divisorSheafChartTrivializationRestrict_eq R hm,
    divisorSheafChartTrivializationRestrict_eq R hn]
  let B := CommRingCat.of (affineChartRing R Φ.lattice δ.val)
  let t := (chartRestrictRingHom R hδ).hom
    (cartierTransitionUnit R hm hn : affineChartRing R Φ.lattice (σ ⊓ τ).val)
  let u : ModuleCat.of B B ⟶ ModuleCat.of B B := ModuleCat.ofHom (LinearMap.mulLeft B t)
  -- Read the endomorphism of the associated sheaf on the structure sheaf via `tildeSelf`.
  change _ = (tildeSelf (R := B)).inv ≫ (tilde.functor B).map u ≫ tildeSelf.hom
  rw [Iso.comp_inv_eq, ← cancel_mono (Φ.restrictDivisorSheafIso R a δ).hom, Category.assoc,
    Φ.divisorSheafChartTrivialization_hom_comp_restrictDivisorSheafIso_hom R]
  simp only [Φ.divisorSheafChartTrivialization_hom_comp_restrictDivisorSheafIso_hom R]
  -- Both affine chart identifications are on `Spec B`, which is hidden in the chart abbreviation.
  erw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp]
  congr 2
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  have h := coneDivisorSectionsCartierEquiv_symm_restrict_cartierEquiv R hm hn hδ 1
  rw [map_one (chartRestrictRingHom R (hδ.trans inf_le_left)).hom, one_mul] at h
  have hframe := coneDivisorSectionsRestrictHom_cartierEquiv_one R hm (hδ.trans inf_le_left)
  have h' := (LinearEquiv.symm_apply_eq _).mp h
  have hrestrict : Φ.coneDivisorSectionsRestrict (hδ.trans inf_le_left) a
        (coneDivisorSectionsCartierEquiv (R := R) hm 1) =
      coneDivisorSectionsRestrictHom R (hδ.trans inf_le_left) a
        (coneDivisorSectionsCartierEquiv (R := R) hm 1) :=
    Subtype.ext ((coe_coneDivisorSectionsRestrict ..).trans
      (coe_coneDivisorSectionsRestrictHom_apply R _ _).symm)
  simp only [u, LinearEquiv.toModuleIso_hom, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one, LinearEquiv.coe_toLinearMap]
  exact hframe.symm.trans (hrestrict.symm.trans h')

variable (Φ) in
/-- An invariant divisor admits `divisorSheaf` as an invertible sheaf whenever every cone of `Φ`
supports a local Cartier character `m`. -/
theorem isInvertible_divisorSheaf_of_exists_cartier (a : Φ.Ray → ℤ)
    (ha : ∀ σ : Φ.cones, ∃ m : N →+ ℤ, ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Φ.finiteFanScheme R) (Φ.divisorSheaf R a) := by
  refine (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_forall_restrict
    (Φ.affineChartOpenCover R) (Φ.divisorSheaf R a)).2 fun σ ↦ ?_
  obtain ⟨m, hm⟩ := ha σ
  exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _).prop_of_iso
    (Φ.divisorSheafChartTrivialization R hm)
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_tensorUnit _)

variable (Φ) in
/-- Over a regular fan, every integer invariant divisor gives an invertible sheaf. -/
theorem isInvertible_divisorSheaf_of_isRegular (hΦ : Φ.IsRegular) (a : Φ.Ray → ℤ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Φ.finiteFanScheme R) (Φ.divisorSheaf R a) :=
  Φ.isInvertible_divisorSheaf_of_exists_cartier R a fun σ ↦
    exists_forall_ray_le_eq_neg (isRegular_iff.mp hΦ σ.val σ.property) a

variable (Φ) in
/-- The line bundle `O(D)` on `X_{Φ,R}` associated to an invariant divisor whose divisor sheaf is
invertible. -/
def divisorInvertibleSheaf (a : Φ.Ray → ℤ)
    [h : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Φ.finiteFanScheme R) (Φ.divisorSheaf R a)] :
    TauCeti.AlgebraicGeometry.InvertibleSheaf (Φ.finiteFanScheme R) :=
  ⟨Φ.divisorSheaf R a, h⟩

/-- The underlying module sheaf of the line bundle of an invariant divisor is `O(D)`. -/
@[simp]
theorem divisorInvertibleSheaf_obj (a : Φ.Ray → ℤ)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Φ.finiteFanScheme R) (Φ.divisorSheaf R a)] :
    (Φ.divisorInvertibleSheaf R a).obj = Φ.divisorSheaf R a :=
  (rfl)

end Invertibility

section GlobalCartier

variable (R : Type u) [CommRing R] {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i) {a : Φ.Ray → ℤ} {m : N →+ ℤ}
  (hm : ∀ ρ : Φ.Ray, m ρ.primitiveGenerator = -a ρ)

private theorem cartierFrame_transition_toOpen {τ σ : Φ.cones} (f : τ ⟶ σ)
    (U : (colimit (Φ.affineChartDiagram R)).Opens) :
    ((Φ.divisorSheafGlueData R a).transition f).app U
        (tilde.toOpen (Φ.coneDivisorSectionsModuleCat R σ a)
          (colimit.ι (Φ.affineChartDiagram R) σ ⁻¹ᵁ U)
          (coneDivisorSectionsCartierEquiv (R := R) (fun ρ _ ↦ hm ρ) 1)) =
      tilde.toOpen (Φ.coneDivisorSectionsModuleCat R τ a)
        (colimit.ι (Φ.affineChartDiagram R) τ ⁻¹ᵁ U)
        (coneDivisorSectionsCartierEquiv (R := R) (fun ρ _ ↦ hm ρ) 1) := by
  -- The gluing maps use the underlying presheaf on the preimage opens.
  erw [(Φ.divisorSheafGlueData R a).transition_app_apply f U]
  erw [Φ.divisorSheafGlueData_map_toOpen R a f (colimit.ι (Φ.affineChartDiagram R) σ ⁻¹ᵁ U)
    (coneDivisorSectionsCartierEquiv (R := R) (fun ρ _ ↦ hm ρ) 1)]
  rw [coneDivisorSectionsRestrictHom_cartierEquiv_one]
  exact ConcreteCategory.congr_hom (tilde.toOpen_res
    (Φ.coneDivisorSectionsModuleCat R τ a)
    ((Φ.affineChartDiagram R).map f ⁻¹ᵁ (colimit.ι (Φ.affineChartDiagram R) σ ⁻¹ᵁ U))
    (colimit.ι (Φ.affineChartDiagram R) τ ⁻¹ᵁ U)
    (eqToHom (by rw [← colimit.w (Φ.affineChartDiagram R) f]; rfl))) _

private theorem cartierFrame_compat {τ σ : Φ.cones} (f : τ ⟶ σ) :
    (SheafOfModules.unitToPushforwardObjUnit (Φ.affineChartι R σ).toRingCatSheafHom ≫
        (Scheme.Modules.pushforward (Φ.affineChartι R σ)).map
          (cartierFrameIso R (fun ρ _ ↦ hm ρ)).hom) ≫
      (Φ.divisorSheafGlueData R a).transition f =
    SheafOfModules.unitToPushforwardObjUnit (Φ.affineChartι R τ).toRingCatSheafHom ≫
      (Scheme.Modules.pushforward (Φ.affineChartι R τ)).map
        (cartierFrameIso R (fun ρ _ ↦ hm ρ)).hom := by
  apply (Scheme.Modules.unitHomEquivTop _).injective
  -- The glued sheaf lives on the colimit presenting the fan scheme.
  erw [Scheme.Modules.unitHomEquivTop_comp]
  have hchart (ρ : Φ.cones) :
      (((Scheme.Modules.pushforward (Φ.affineChartι R ρ)).obj
          (tilde (Φ.coneDivisorSectionsModuleCat R ρ a))).unitHomEquivTop
        (SheafOfModules.unitToPushforwardObjUnit (Φ.affineChartι R ρ).toRingCatSheafHom ≫
          (Scheme.Modules.pushforward (Φ.affineChartι R ρ)).map
            (cartierFrameIso R (fun ρ _ ↦ hm ρ)).hom)) =
      tilde.toOpen (Φ.coneDivisorSectionsModuleCat R ρ a) (Φ.affineChartι R ρ ⁻¹ᵁ ⊤)
        (coneDivisorSectionsCartierEquiv (R := R) (fun ρ _ ↦ hm ρ) 1) := by
    rw [Scheme.Modules.unitHomEquivTop_apply]
    -- Evaluating the pushforward on the unit first applies the chart ring map.
    change (cartierFrameIso R (σ := ρ) (fun ρ _ ↦ hm ρ)).hom.app (Φ.affineChartι R ρ ⁻¹ᵁ ⊤)
      ((Φ.affineChartι R ρ).app ⊤ 1) = _
    rw [map_one ((Φ.affineChartι R ρ).app ⊤).hom, cartierFrameIso_hom_app_one]
  erw [hchart σ, hchart τ]
  exact Φ.cartierFrame_transition_toOpen R hm f ⊤

/-- The morphism `𝒪_{X_{Φ,R}} ⟶ O(D)` induced by a single Cartier character on all charts. -/
def divisorSheafHomOfGlobalCartier :
    (𝟙_ (Φ.finiteFanScheme R).Modules) ⟶ Φ.divisorSheaf R a :=
  (Φ.divisorSheafGlueData R a).lift
    (fun σ ↦ SheafOfModules.unitToPushforwardObjUnit (Φ.affineChartι R σ).toRingCatSheafHom ≫
      (Scheme.Modules.pushforward (Φ.affineChartι R σ)).map
        (cartierFrameIso R (fun ρ _ ↦ hm ρ)).hom)
    (fun f ↦ Φ.cartierFrame_compat R hm f)

/-- Projecting the global Cartier morphism onto a chart recovers the local Cartier frame. -/
@[reassoc]
theorem divisorSheafHomOfGlobalCartier_comp_π (σ : Φ.cones) :
    Φ.divisorSheafHomOfGlobalCartier R hm ≫ (Φ.divisorSheafGlueData R a).π σ =
      SheafOfModules.unitToPushforwardObjUnit (Φ.affineChartι R σ).toRingCatSheafHom ≫
        (Scheme.Modules.pushforward (Φ.affineChartι R σ)).map
          ((Φ.divisorSheafChartTrivialization R (fun ρ _ ↦ hm ρ)).hom ≫
            (Φ.restrictDivisorSheafIso R a σ).hom) := by
  rw [Φ.divisorSheafChartTrivialization_hom_comp_restrictDivisorSheafIso_hom R]
  exact (Φ.divisorSheafGlueData R a).lift_π _ _ _

private theorem restrict_divisorSheafHomOfGlobalCartier (σ : Φ.cones) :
    (Scheme.Modules.restrictUnitIso (Φ.affineChartι R σ)).inv ≫
        (Scheme.Modules.restrictFunctor (Φ.affineChartι R σ)).map
          (Φ.divisorSheafHomOfGlobalCartier R hm) =
      (Φ.divisorSheafChartTrivialization R (fun ρ _ ↦ hm ρ)).hom := by
  let j := Φ.affineChartι R σ
  have hunit := (Equiv.symm_apply_eq _).2
    (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom j).symm
  have hchart : (Φ.restrictDivisorSheafIso R a σ).hom =
      (Scheme.Modules.restrictFunctorIsoPullback j).hom.app (Φ.divisorSheaf R a) ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm
          ((Φ.divisorSheafGlueData R a).π σ) :=
    (Φ.restrictDivisorSheafIso_hom R a σ).trans
      (((Φ.divisorSheafGlueData R a).restrictGluedHom_eq σ).trans
        (Scheme.Modules.restrictFunctorIsoPullback_hom_app_comp_homEquiv_symm j _).symm)
  have hnat := (Scheme.Modules.restrictFunctorIsoPullback j).hom.naturality
    (Φ.divisorSheafHomOfGlobalCartier R hm)
  apply (cancel_mono (Φ.restrictDivisorSheafIso R a σ).hom).mp
  -- Read the glued chart projection through the restriction–pullback comparison.
  conv_lhs =>
    erw [Category.assoc, hchart, reassoc_of% hnat, ← Adjunction.homEquiv_naturality_left_symm,
      Φ.divisorSheafHomOfGlobalCartier_comp_π R hm, Adjunction.homEquiv_naturality_right_symm,
      hunit, ← Category.assoc ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app _),
      Scheme.Modules.restrictFunctorIsoPullback_unit, Iso.inv_hom_id_assoc]

/-- The global Cartier morphism is an isomorphism by its restriction to the chart cover. -/
instance isIso_divisorSheafHomOfGlobalCartier : IsIso (Φ.divisorSheafHomOfGlobalCartier R hm) := by
  have hcov : TopologicalSpace.IsOpenCover fun σ ↦ (Φ.affineChartι R σ).opensRange := by
    exact (Φ.affineChartOpenCover R).isOpenCover_opensRange
  rw [Scheme.Modules.isIso_iff_of_isOpenCover_opensRange (Φ.affineChartι R) hcov]
  intro σ
  apply (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback _) _).mp
  let e := Scheme.Modules.restrictUnitIso (Φ.affineChartι R σ)
  have h := (Iso.inv_comp_eq e).mp (Φ.restrict_divisorSheafHomOfGlobalCartier R hm σ)
  exact h ▸ inferInstanceAs (IsIso (e.hom ≫
    (Φ.divisorSheafChartTrivialization R (fun ρ _ ↦ hm ρ)).hom))

/-- A single Cartier character on all charts gives a global trivialization of `O(D)`. -/
def divisorSheafIsoOfGlobalCartier : (𝟙_ (Φ.finiteFanScheme R).Modules) ≅ Φ.divisorSheaf R a :=
  asIso (Φ.divisorSheafHomOfGlobalCartier R hm)

/-- The restriction of a global Cartier trivialization is the chart trivialization given by
the same character. -/
theorem restrict_divisorSheafIsoOfGlobalCartier_hom (σ : Φ.cones) :
    (Scheme.Modules.restrictUnitIso (Φ.affineChartι R σ)).inv ≫
        (Scheme.Modules.restrictFunctor (Φ.affineChartι R σ)).map
          (Φ.divisorSheafIsoOfGlobalCartier R hm).hom =
      (Φ.divisorSheafChartTrivialization R (fun ρ _ ↦ hm ρ)).hom :=
  Φ.restrict_divisorSheafHomOfGlobalCartier R hm σ

/-- The weight-zero frame trivializes the zero divisor sheaf over any coefficient ring. -/
def divisorSheafZeroIso : (𝟙_ (Φ.finiteFanScheme R).Modules) ≅ Φ.divisorSheaf R 0 :=
  Φ.divisorSheafIsoOfGlobalCartier R (m := 0) (fun _ ↦ rfl)

/-- The zero divisor has the weight-zero trivialization on every chart. -/
theorem restrict_divisorSheafZeroIso_hom (σ : Φ.cones) :
    (Scheme.Modules.restrictUnitIso (Φ.affineChartι R σ)).inv ≫
        (Scheme.Modules.restrictFunctor (Φ.affineChartι R σ)).map (Φ.divisorSheafZeroIso R).hom =
      (Φ.divisorSheafChartTrivialization R (a := 0) (m := 0) (fun _ _ ↦ rfl)).hom :=
  Φ.restrict_divisorSheafIsoOfGlobalCartier_hom R (m := 0) (fun _ ↦ rfl) σ

end GlobalCartier

end TauCeti.Toric.Fan
