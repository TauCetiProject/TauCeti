/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.Geometry.Toric.Algebraic.Fan.Divisor.Sheaf
public import TauCeti.Geometry.Toric.Algebraic.Regular

/-!
# Line-bundle structure of Cartier invariant divisors on toric schemes

For an invariant divisor `D = ∑ a_ρ D_ρ` on a fan `Φ`, every local Cartier character `m_σ : M`
with `m_σ(v_ρ) = -a_ρ` for all rays `ρ ≤ σ` trivializes `S_σ(D)` over `R[P_σ]` via
`TauCeti.Toric.Fan.coneDivisorSectionsCartierEquiv`. On overlaps `σ ⊓ τ`, two frames `m_σ` and
`m_τ` differ by the unit `χ^{m_σ - m_τ}` in `R[(σ ⊓ τ)ᵛ]`.

This file promotes those frames to the glued sheaf `O(D) = Φ.divisorSheaf R a`: transition units
and their cocycle law, chart trivializations `𝒪_{U_σ} ≅ O(D)|_{U_σ}` and overlap transition
automorphisms, invertibility for locally Cartier divisors (in particular over regular fans), and
global triviality for `D = 0`.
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
@[expose] def cartierTransitionUnit (R : Type*) [CommSemiring R] {σ τ : Φ.cones} {a : Φ.Ray → ℤ}
    {m n : N →+ ℤ} (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ) :
    (affineChartRing R Φ.lattice (σ ⊓ τ).val)ˣ where
  val := single ⟨m - n, sub_mem_dualSemigroup_inf hm hn⟩ 1
  inv := single ⟨n - m, inf_comm τ σ ▸ sub_mem_dualSemigroup_inf hn hm⟩ 1
  val_inv := by
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    have h0 : (⟨m - n, sub_mem_dualSemigroup_inf hm hn⟩ :
        dualSemigroup Φ.lattice (σ ⊓ τ).val) +
        ⟨n - m, inf_comm τ σ ▸ sub_mem_dualSemigroup_inf hn hm⟩ = 0 := by ext x; simp
    rw [h0, ← AddMonoidAlgebra.one_def]
  inv_val := by
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    have h0 : (⟨n - m, inf_comm τ σ ▸ sub_mem_dualSemigroup_inf hn hm⟩ :
        dualSemigroup Φ.lattice (σ ⊓ τ).val) +
        ⟨m - n, sub_mem_dualSemigroup_inf hm hn⟩ = 0 := by ext x; simp
    rw [h0, ← AddMonoidAlgebra.one_def]

/-- The underlying monomial of `cartierTransitionUnit`. -/
@[simp]
theorem cartierTransitionUnit_val {σ τ : Φ.cones} {a : Φ.Ray → ℤ} {m n : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ) :
    ((cartierTransitionUnit R hm hn : affineChartRing R Φ.lattice (σ ⊓ τ).val)) =
      single ⟨m - n, sub_mem_dualSemigroup_inf hm hn⟩ 1 := rfl

/-- The underlying monomial of the inverse of `cartierTransitionUnit`. -/
@[simp]
theorem cartierTransitionUnit_inv_val {σ τ : Φ.cones} {a : Φ.Ray → ℤ} {m n : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ) :
    (((cartierTransitionUnit R hm hn)⁻¹ : (affineChartRing R Φ.lattice (σ ⊓ τ).val)ˣ) :
        affineChartRing R Φ.lattice (σ ⊓ τ).val) =
      single ⟨n - m, inf_comm τ σ ▸ sub_mem_dualSemigroup_inf hn hm⟩ 1 := rfl

/-- Mapping a transition unit into `R[M]` recovers the character monomial `χ^{m - n}`. -/
theorem mapDomain_cartierTransitionUnit {σ τ : Φ.cones} {a : Φ.Ray → ℤ} {m n : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (hn : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → n ρ.primitiveGenerator = -a ρ) :
    mapDomain Subtype.val
        (cartierTransitionUnit R hm hn : affineChartRing R Φ.lattice (σ ⊓ τ).val) =
      single (m - n) (1 : R) := by
  simp [AddMonoidAlgebra.mapDomain_single]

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

private theorem mapDomain_chartRestrictRingHom {α β : Φ.cones} (hαβ : α ≤ β)
    (y : affineChartRing R Φ.lattice β.val) :
    mapDomain Subtype.val ((chartRestrictRingHom R hαβ).hom y) = mapDomain Subtype.val y := by
  have hcomp : (AddMonoidAlgebra.mapDomainRingHom R (dualSemigroup Φ.lattice α.val).subtype).comp
      (chartRestrictRingHom R hαβ).hom =
      AddMonoidAlgebra.mapDomainRingHom R (dualSemigroup Φ.lattice β.val).subtype := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro r; simp
    · intro g; simp [chartRestrictRingHom, AddMonoidAlgebra.mapDomain_single]
  exact congrArg (fun f : affineChartRing R Φ.lattice β.val →+* _ ↦ f y) hcomp

private theorem mapDomain_mul_chart {δ : Φ.cones} (u v : affineChartRing R Φ.lattice δ.val) :
    mapDomain Subtype.val (u * v) = mapDomain Subtype.val u * mapDomain Subtype.val v :=
  (AddMonoidAlgebra.mapDomainRingHom R (dualSemigroup Φ.lattice δ.val).subtype).map_mul u v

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
  rw [mapDomain_mul_chart, mapDomain_chartRestrictRingHom, mapDomain_chartRestrictRingHom,
    mapDomain_chartRestrictRingHom, mapDomain_cartierTransitionUnit,
    mapDomain_cartierTransitionUnit, mapDomain_cartierTransitionUnit,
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
  rw [mapDomain_coneDivisorSectionsCartierEquiv_symm, coe_coneDivisorSectionsRestrict,
    coe_coneDivisorSectionsCartierEquiv, mapDomain_mul_chart, mapDomain_chartRestrictRingHom,
    mapDomain_chartRestrictRingHom, mapDomain_cartierTransitionUnit, mul_assoc,
    AddMonoidAlgebra.single_mul_single, one_mul, sub_eq_add_neg]
  rfl

end OverlapAlgebra

section Invertibility

variable (R : Type u) [CommRing R] {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

private def tildeSelfUnit (A : CommRingCat.{u}) :
    tilde (ModuleCat.of A A) ≅ 𝟙_ (Spec A).Modules :=
  tildeSelf (R := A)

private def tildeMapIso {A : CommRingCat.{u}} {M N : ModuleCat.{u} A} (e : M ≅ N) :
    tilde M ≅ tilde N :=
  (tilde.functor A).mapIso e

private def tildeMapHom {A : CommRingCat.{u}} {M N : ModuleCat.{u} A} (f : M ⟶ N) :
    tilde M ⟶ tilde N :=
  (tilde.functor A).map f

private def restrictTensorUnitIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    (𝟙_ Y.Modules).restrict f ≅ 𝟙_ X.Modules :=
  Scheme.Modules.restrictUnitIso f

private def unitToPushforward {X Y : Scheme.{u}} (f : X ⟶ Y) :
    𝟙_ Y.Modules ⟶ (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules) :=
  _root_.SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom

private theorem homEquiv_symm_unitToPushforward {X Y : Scheme.{u}} (j : X ⟶ Y) :
    ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv
      (𝟙_ Y.Modules) (𝟙_ X.Modules)).symm (unitToPushforward j) =
      (Scheme.Modules.pullbackObjUnitIso j).hom :=
  ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).injective
    (by
      rw [Equiv.apply_symm_apply,
        Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom]
      rfl)

private theorem comp_pushforward_unit_app_one {X Y : Scheme.{u}} (j : X ⟶ Y)
    {F : X.Modules} {G : Y.Modules}
    (φ : (𝟙_ X.Modules) ⟶ F) (ψ : (Scheme.Modules.pushforward j).obj F ⟶ G) (U : Y.Opens) :
    (((unitToPushforward j ≫ (Scheme.Modules.pushforward j).map φ) ≫ ψ).app U) (1 : Γ(Y, U)) =
      ψ.app U (φ.app (j ⁻¹ᵁ U) (j.app U 1)) := rfl

private theorem unit_pushforward_map_app_one {X Y : Scheme.{u}} (j : X ⟶ Y) {F : X.Modules}
    (φ : (𝟙_ X.Modules) ⟶ F) (U : Y.Opens) :
    ((unitToPushforward j ≫ (Scheme.Modules.pushforward j).map φ).app U) (1 : Γ(Y, U)) =
      φ.app (j ⁻¹ᵁ U) (j.app U 1) := rfl

private theorem presheaf_map_comp_apply {X : Scheme.{u}} (F : X.Modules) :
    ∀ {U V W : X.Opens} (f : Opposite.op U ⟶ Opposite.op V)
      (g : Opposite.op V ⟶ Opposite.op W) (x),
      F.presheaf.map g (F.presheaf.map f x) = F.presheaf.map (f ≫ g) x :=
  fun _ _ _ ↦ (Functor.map_comp_apply F.presheaf _ _ _).symm

private theorem comp_pushforwardCongr_val_app {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    {M : Y.Modules} {N : X.Modules} (φ : M ⟶ (Scheme.Modules.pushforward f).obj N)
    (U : Y.Opens) (y : Γ(M, U)) :
    ((φ ≫ (Scheme.Modules.pushforwardCongr h).hom.app N).val.app (.op U)) y =
      N.presheaf.map (eqToHom (by rw [h])).op (φ.app U y) := by
  change ((φ ≫ (Scheme.Modules.pushforwardCongr h).hom.app N).app U) y = _
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforwardCongr_hom_app_app]
  erw [ConcreteCategory.comp_apply]

private theorem isOpenImmersion_specMap_chartRestrictRingHom {τ σ : Φ.cones} (h : τ ≤ σ) :
    IsOpenImmersion (Spec.map (chartRestrictRingHom R h)) := by
  rw [spec_map_chartRestrictRingHom R (homOfLE h)]
  exact isOpenImmersion_affineChartDiagram_map R (homOfLE h)

private theorem specMap_chartRestrictRingHom_comp_affineChartι {τ σ : Φ.cones} (h : τ ≤ σ) :
    Spec.map (chartRestrictRingHom R h) ≫ Φ.affineChartι R σ = Φ.affineChartι R τ := by
  rw [spec_map_chartRestrictRingHom R (homOfLE h)]
  exact colimit.w (Φ.affineChartDiagram R) (homOfLE h)

private def divisorSheafπ (σ : Φ.cones) (a : Φ.Ray → ℤ) :
    Φ.divisorSheaf R a ⟶
      (Scheme.Modules.pushforward (Φ.affineChartι R σ)).obj
        (tilde (Φ.coneDivisorSectionsModuleCat R σ a)) :=
  (Φ.divisorSheafGlueData R a).π σ

private theorem restrictDivisorSheafIso_hom_eq (σ : Φ.cones) (a : Φ.Ray → ℤ) :
    (Φ.restrictDivisorSheafIso R a σ).hom =
      (Scheme.Modules.restrictFunctorIsoPullback (Φ.affineChartι R σ)).hom.app
          (Φ.divisorSheaf R a) ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction (Φ.affineChartι R σ)).homEquiv
          (Φ.divisorSheaf R a) (tilde (Φ.coneDivisorSectionsModuleCat R σ a))).symm
          (Φ.divisorSheafπ R σ a) := by
  refine Eq.trans ?_ (Scheme.Modules.restrictFunctorIsoPullback_hom_app_comp_homEquiv_symm
    (Φ.affineChartι R σ) ((Φ.divisorSheafGlueData R a).π σ)).symm
  rw [Φ.restrictDivisorSheafIso_hom R a σ]
  exact (Φ.divisorSheafGlueData R a).restrictGluedHom_eq σ

variable (Φ) in
/-- The trivialization `𝒪_{U_σ} ≅ O(D)|_{U_σ}` determined by a local Cartier frame `m` on `σ`. -/
def divisorSheafChartTrivialization {σ : Φ.cones} {a : Φ.Ray → ℤ} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) :
    (𝟙_ (affineChart R Φ.lattice σ).Modules) ≅
      (Φ.divisorSheaf R a).restrict (Φ.affineChartι R σ) :=
  (tildeSelfUnit _).symm ≪≫
    tildeMapIso (coneDivisorSectionsCartierEquiv (R := R) hm).toModuleIso ≪≫
    (Φ.restrictDivisorSheafIso R a σ).symm

/-- Reading a Cartier chart trivialization through `restrictDivisorSheafIso` gives the `tilde`
map of `coneDivisorSectionsCartierEquiv`. -/
@[simp]
theorem divisorSheafChartTrivialization_hom_comp_restrictDivisorSheafIso_hom {σ : Φ.cones}
    {a : Φ.Ray → ℤ} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) :
    (Φ.divisorSheafChartTrivialization R hm).hom ≫ (Φ.restrictDivisorSheafIso R a σ).hom =
      (tildeSelf (R := CommRingCat.of (affineChartRing R Φ.lattice σ.val))).inv ≫
        (tilde.functor _).map (coneDivisorSectionsCartierEquiv (R := R) hm).toModuleIso.hom := by
  dsimp only [divisorSheafChartTrivialization]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [Iso.inv_hom_id, Category.comp_id]
  rfl

private theorem divisorSheafChartTrivialization_hom_comp_restrict_eq {σ : Φ.cones}
    {a : Φ.Ray → ℤ} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) :
    (Φ.divisorSheafChartTrivialization R hm).hom ≫ (Φ.restrictDivisorSheafIso R a σ).hom =
      (tildeSelfUnit (CommRingCat.of (affineChartRing R Φ.lattice σ.val))).inv ≫
        tildeMapHom (coneDivisorSectionsCartierEquiv (R := R) hm).toModuleIso.hom := by
  dsimp only [divisorSheafChartTrivialization]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [Iso.inv_hom_id, Category.comp_id]
  rfl

variable (Φ) in
/-- Restricting `divisorSheafChartTrivialization` along a face morphism `f : τ ⟶ σ` in the fan
diagram to `(Φ.divisorSheaf R a).restrict (Φ.affineChartι R τ)`. -/
def divisorSheafChartTrivializationRestrict {σ τ : Φ.cones} {a : Φ.Ray → ℤ} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) (f : τ ⟶ σ) :
    (𝟙_ (affineChart R Φ.lattice τ).Modules) ≅
      (Φ.divisorSheaf R a).restrict (Φ.affineChartι R τ) :=
  letI := isOpenImmersion_specMap_chartRestrictRingHom R (leOfHom f)
  letI : IsOpenImmersion (Spec.map (chartRestrictRingHom R (leOfHom f)) ≫ Φ.affineChartι R σ) :=
    IsOpenImmersion.comp _ _
  (restrictTensorUnitIso (Spec.map (chartRestrictRingHom R (leOfHom f)))).symm ≪≫
    (Scheme.Modules.restrictFunctor (Spec.map (chartRestrictRingHom R (leOfHom f)))).mapIso
      (Φ.divisorSheafChartTrivialization R hm) ≪≫
    ((Scheme.Modules.restrictFunctorComp (Spec.map (chartRestrictRingHom R (leOfHom f)))
      (Φ.affineChartι R σ)).app (Φ.divisorSheaf R a)).symm ≪≫
    (Scheme.Modules.restrictFunctorCongr
      (Φ.specMap_chartRestrictRingHom_comp_affineChartι R (leOfHom f))).app (Φ.divisorSheaf R a)

private theorem unit_app_eq_of_one {X : Scheme.{u}} {N : X.Modules}
    {φ ψ : (𝟙_ X.Modules) ⟶ N} (U : X.Opens)
    (h : φ.app U (1 : Γ(X, U)) = ψ.app U (1 : Γ(X, U))) (r : Γ(X, U)) :
    φ.app U r = ψ.app U r := by
  have hr : r = r • (1 : Γ(X, U)) := ((smul_eq_mul r 1).trans (mul_one r)).symm
  have h1 : φ.app U r = r • φ.app U (1 : Γ(X, U)) := by
    conv_lhs => rw [hr]
    exact (φ.val.app (.op U)).hom.map_smul r (1 : Γ(X, U))
  have h2 : ψ.app U r = r • ψ.app U (1 : Γ(X, U)) := by
    conv_lhs => rw [hr]
    exact (ψ.val.app (.op U)).hom.map_smul r (1 : Γ(X, U))
  exact h1.trans ((congrArg (r • ·) h).trans h2.symm)

private theorem tilde_toOpen_one (A : CommRingCat.{u}) (U : (Spec A).Opens) :
    tilde.toOpen (ModuleCat.of A A) U (1 : A) = (1 : Γ(Spec A, U)) :=
  Subtype.ext (funext fun _ ↦ Localization.mk_one)

private theorem tilde_unit_hom_ext_one {A : CommRingCat.{u}} {N : (Spec A).Modules}
    {φ ψ : (𝟙_ (Spec A).Modules) ⟶ N}
    (h : φ.app ⊤ (1 : Γ(Spec A, ⊤)) = ψ.app ⊤ (1 : Γ(Spec A, ⊤))) : φ = ψ :=
  TauCeti.AlgebraicGeometry.tilde_hom_ext (R := A) (M := ModuleCat.of A A) fun x ↦
    ((Scheme.Modules.Hom.app_apply φ ⊤ _).symm.trans
      (unit_app_eq_of_one ⊤ h (tilde.toOpen (ModuleCat.of A A) ⊤ x))).trans
      (Scheme.Modules.Hom.app_apply ψ ⊤ _)

private theorem divisorSheafGlueData_map_val_app {σ τ : Φ.cones} (a : Φ.Ray → ℤ)
    (f : τ ⟶ σ) (V : (affineChart R Φ.lattice σ).Opens)
    (y : Γ(tilde (Φ.coneDivisorSectionsModuleCat R σ a), V)) :
    ((Φ.divisorSheafGlueData R a).map f).val.app (.op V) y =
      (tilde (Φ.coneDivisorSectionsModuleCat R τ a)).presheaf.map
        (eqToHom (show (Φ.affineChartDiagram R).map f ⁻¹ᵁ V =
          Spec.map (chartRestrictRingHom R (leOfHom f)) ⁻¹ᵁ V by
            rw [spec_map_chartRestrictRingHom R f]; rfl)).op
        ((TauCeti.AlgebraicGeometry.tildeToPushforward (chartRestrictRingHom R (leOfHom f))
          (coneDivisorSectionsRestrictHom R (leOfHom f) a)).app V y) := by
  rw [divisorSheafGlueData_map]
  exact comp_pushforwardCongr_val_app (spec_map_chartRestrictRingHom R f) _ V y

private theorem restrictDivisorSheafIso_comp_face {σ τ : Φ.cones} (a : Φ.Ray → ℤ) (f : τ ⟶ σ)
    [IsOpenImmersion (Spec.map (chartRestrictRingHom R (leOfHom f)))]
    [IsOpenImmersion (Spec.map (chartRestrictRingHom R (leOfHom f)) ≫ Φ.affineChartι R σ)] :
    ((Scheme.Modules.restrictFunctorCongr
        (Φ.specMap_chartRestrictRingHom_comp_affineChartι R (leOfHom f))).app
        (Φ.divisorSheaf R a)).hom ≫
      (Φ.restrictDivisorSheafIso R a τ).hom =
    ((Scheme.Modules.restrictFunctorComp (Spec.map (chartRestrictRingHom R (leOfHom f)))
        (Φ.affineChartι R σ)).app (Φ.divisorSheaf R a)).hom ≫
      (Scheme.Modules.restrictFunctor (Spec.map (chartRestrictRingHom R (leOfHom f)))).map
        (Φ.restrictDivisorSheafIso R a σ).hom ≫
      ((Scheme.Modules.restrictAdjunction (Spec.map (chartRestrictRingHom R (leOfHom f)))).homEquiv
        _ _).symm
        (TauCeti.AlgebraicGeometry.tildeToPushforward (chartRestrictRingHom R (leOfHom f))
          (coneDivisorSectionsRestrictHom R (leOfHom f) a)) := by
  refine Scheme.Modules.hom_ext _ _ fun W ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  let g := Spec.map (chartRestrictRingHom R (leOfHom f))
  have heq : (g ≫ Φ.affineChartι R σ) ''ᵁ W = Φ.affineChartι R τ ''ᵁ W :=
    TopologicalSpace.Opens.ext (by simp [g, Φ.specMap_chartRestrictRingHom_comp_affineChartι R])
  have him : Φ.affineChartι R σ ''ᵁ (g ''ᵁ W) = Φ.affineChartι R τ ''ᵁ W :=
    (Scheme.Hom.comp_image g (Φ.affineChartι R σ) W).symm.trans heq
  let s₀ : (Φ.divisorSheaf R a).presheaf.obj (.op ((g ≫ Φ.affineChartι R σ) ''ᵁ W)) := s
  have hpi := (Φ.divisorSheafGlueData R a).transition_app_π_app f (Φ.affineChartι R τ ''ᵁ W)
    ((Φ.divisorSheaf R a).presheaf.map (eqToHom heq.symm).op s₀)
  have htr := (Φ.divisorSheafGlueData R a).transition_app_apply f (Φ.affineChartι R τ ''ᵁ W)
    (((Φ.divisorSheafGlueData R a).π σ).app (Φ.affineChartι R τ ''ᵁ W)
      ((Φ.divisorSheaf R a).presheaf.map (eqToHom heq.symm).op s₀))
  have hpinat := NatTrans.naturality_apply (Φ.divisorSheafπ R σ a).mapPresheaf
    (eqToHom him.symm).op ((Φ.divisorSheaf R a).presheaf.map
      (eqToHom (Scheme.Hom.comp_image g (Φ.affineChartι R σ) W).symm).op s₀)
  have hcon := NatTrans.naturality_apply (TauCeti.AlgebraicGeometry.tildeToPushforward
    (chartRestrictRingHom R (leOfHom f))
    (coneDivisorSectionsRestrictHom R (leOfHom f) a)).mapPresheaf
    (eqToHom (show Φ.affineChartι R σ ⁻¹ᵁ (Φ.affineChartι R τ ''ᵁ W) = g ''ᵁ W by
      rw [← him, (Φ.affineChartι R σ).preimage_image_eq])).op
    ((tilde _).presheaf.map (eqToHom ((Φ.affineChartι R σ).preimage_image_eq (g ''ᵁ W)).symm).op
      (((Φ.divisorSheafGlueData R a).π σ).app (Φ.affineChartι R σ ''ᵁ (g ''ᵁ W))
        ((Φ.divisorSheaf R a).presheaf.map
          (eqToHom (Scheme.Hom.comp_image g (Φ.affineChartι R σ) W).symm).op s₀)))
  erw [← Functor.map_comp_apply] at hcon
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Adjunction.homEquiv_counit, Scheme.Modules.restrictAdjunction_counit_app_app]
  erw [Φ.restrictDivisorSheafIso_hom_app_apply R a τ W,
    Φ.restrictDivisorSheafIso_hom_app_apply R a σ (g ''ᵁ W),
    ConcreteCategory.congr_hom (Scheme.Modules.restrictFunctorCongr_hom_app_app
      (Φ.specMap_chartRestrictRingHom_comp_affineChartι R (leOfHom f)) (Φ.divisorSheaf R a)) s,
    ConcreteCategory.congr_hom (Scheme.Modules.restrictFunctorComp_hom_app_app g
      (Φ.affineChartι R σ) (Φ.divisorSheaf R a)) s]
  dsimp only [affineChartι] at hpi htr ⊢
  erw [← hpi, htr]
  change (tilde _).presheaf.map _ (((tilde _).presheaf.map _)
      (((Φ.divisorSheafGlueData R a).map f).val.app (.op _) _)) = _
  erw [Φ.divisorSheafGlueData_map_val_app R a f]
  simp only [divisorSheafπ, Scheme.Modules.mapPresheaf_app,
    Scheme.Modules.pushforward_obj_presheaf_map, Opposite.unop_op] at hpinat hcon ⊢
  have hmerge : (Φ.divisorSheaf R a).presheaf.map (eqToHom heq.symm).op s₀ =
      (Φ.divisorSheaf R a).presheaf.map (eqToHom him.symm).op
        ((Φ.divisorSheaf R a).presheaf.map
          (eqToHom (Scheme.Hom.comp_image g (Φ.affineChartι R σ) W).symm).op s₀) := by
    rw [← Functor.map_comp_apply]; rfl
  erw [hmerge, hpinat, hcon, ConcreteCategory.comp_apply]
  erw [presheaf_map_comp_apply, presheaf_map_comp_apply, presheaf_map_comp_apply]

private theorem restrict_tildeToPushforward_app_toOpen {τ σ : Φ.cones} (a : Φ.Ray → ℤ)
    (f : τ ⟶ σ) [IsOpenImmersion (Spec.map (chartRestrictRingHom R (leOfHom f)))]
    (x : Φ.coneDivisorSectionsModuleCat R σ a) :
    ((Scheme.Modules.restrictFunctor (Spec.map (chartRestrictRingHom R (leOfHom f)))).map
        (TauCeti.AlgebraicGeometry.tildeToPushforward (chartRestrictRingHom R (leOfHom f))
          (coneDivisorSectionsRestrictHom R (leOfHom f) a))).val.app (.op ⊤)
        (tilde.toOpen (Φ.coneDivisorSectionsModuleCat R σ a)
          (Spec.map (chartRestrictRingHom R (leOfHom f)) ''ᵁ ⊤) x) =
      (tilde (Φ.coneDivisorSectionsModuleCat R τ a)).presheaf.map
        (eqToHom ((Spec.map (chartRestrictRingHom R (leOfHom f))).preimage_image_eq ⊤)).op
        (tilde.toOpen (Φ.coneDivisorSectionsModuleCat R τ a) ⊤
          (coneDivisorSectionsRestrictHom R (leOfHom f) a x)) := by
  let g := Spec.map (chartRestrictRingHom R (leOfHom f))
  have hmap : (((Scheme.Modules.restrictFunctor g).map
      (TauCeti.AlgebraicGeometry.tildeToPushforward (chartRestrictRingHom R (leOfHom f))
        (coneDivisorSectionsRestrictHom R (leOfHom f) a))).val.app (.op ⊤))
      (tilde.toOpen (Φ.coneDivisorSectionsModuleCat R σ a) (g ''ᵁ ⊤) x) =
      (TauCeti.AlgebraicGeometry.tildeToPushforward (chartRestrictRingHom R (leOfHom f))
        (coneDivisorSectionsRestrictHom R (leOfHom f) a)).app (g ''ᵁ ⊤)
        (tilde.toOpen _ (g ''ᵁ ⊤) x) := rfl
  have h1 : ∀ y : Γ(tilde (Φ.coneDivisorSectionsModuleCat R σ a), g ''ᵁ ⊤),
      ((TauCeti.AlgebraicGeometry.tildeToPushforward (chartRestrictRingHom R (leOfHom f))
          (coneDivisorSectionsRestrictHom R (leOfHom f) a) ≫
        (Scheme.Modules.pushforwardCongr
          (rfl : Spec.map (chartRestrictRingHom R (leOfHom f)) = g)).hom.app _).val.app
          (.op (g ''ᵁ ⊤))) y =
      ((TauCeti.AlgebraicGeometry.tildeToPushforward (chartRestrictRingHom R (leOfHom f))
        (coneDivisorSectionsRestrictHom R (leOfHom f) a)).app (g ''ᵁ ⊤)) y := by
    intro y
    rw [comp_pushforwardCongr_val_app (rfl : Spec.map (chartRestrictRingHom R (leOfHom f)) = g),
      eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
    rfl
  exact hmap.trans ((h1 _).symm.trans
    (TauCeti.AlgebraicGeometry.tildeToPushforward_comp_pushforwardCongr_toOpen
      (rfl : Spec.map (chartRestrictRingHom R (leOfHom f)) = g)
      (coneDivisorSectionsRestrictHom R (leOfHom f) a) (g ''ᵁ ⊤) x))

private theorem restrict_tildeCartier_eq {σ τ : Φ.cones} {a : Φ.Ray → ℤ} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) (f : τ ⟶ σ)
    [IsOpenImmersion (Spec.map (chartRestrictRingHom R (leOfHom f)))] :
    (restrictTensorUnitIso (Spec.map (chartRestrictRingHom R (leOfHom f)))).inv ≫
        (Scheme.Modules.restrictFunctor (Spec.map (chartRestrictRingHom R (leOfHom f)))).map
          ((tildeSelfUnit (CommRingCat.of (affineChartRing R Φ.lattice σ.val))).inv ≫
            tildeMapHom (coneDivisorSectionsCartierEquiv (R := R) hm).toModuleIso.hom) ≫
        ((Scheme.Modules.restrictAdjunction
          (Spec.map (chartRestrictRingHom R (leOfHom f)))).homEquiv _ _).symm
          (TauCeti.AlgebraicGeometry.tildeToPushforward (chartRestrictRingHom R (leOfHom f))
            (coneDivisorSectionsRestrictHom R (leOfHom f) a)) =
      (tildeSelfUnit (CommRingCat.of (affineChartRing R Φ.lattice τ.val))).inv ≫
        tildeMapHom (coneDivisorSectionsCartierEquiv
          (R := R) (fun ρ hρ ↦ hm ρ (hρ.trans (leOfHom f)))).toModuleIso.hom := by
  refine tilde_unit_hom_ext_one (A := CommRingCat.of (affineChartRing R Φ.lattice τ)) ?_
  let g := Spec.map (chartRestrictRingHom R (leOfHom f))
  rw [Functor.map_comp]
  simp only [Scheme.Modules.Hom.comp_app, Adjunction.homEquiv_counit,
    Scheme.Modules.restrictAdjunction_counit_app_app]
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  have htsS : ((Scheme.Modules.restrictFunctor g).map
      (tildeSelfUnit _).inv).app ⊤ (1 : Γ(affineChart R Φ.lattice σ, g ''ᵁ ⊤)) =
      @tilde.toOpen (CommRingCat.of (affineChartRing R Φ.lattice σ.val))
        (ModuleCat.of _ (affineChartRing R Φ.lattice σ.val)) (g ''ᵁ ⊤) 1 := by
    rw [← tilde_toOpen_one]; rfl
  have htsT : (tildeSelfUnit _).inv.app ⊤ (1 : Γ(affineChart R Φ.lattice τ, ⊤)) =
      @tilde.toOpen (CommRingCat.of (affineChartRing R Φ.lattice τ.val))
        (ModuleCat.of _ (affineChartRing R Φ.lattice τ.val)) ⊤ 1 := (tilde_toOpen_one _ ⊤).symm
  have hru : ((restrictTensorUnitIso g).inv).app ⊤ (1 : Γ(affineChart R Φ.lattice τ, ⊤)) =
      (1 : Γ(affineChart R Φ.lattice σ, g ''ᵁ ⊤)) := map_one (g.appIso ⊤).inv.hom
  have hφ : ((Scheme.Modules.restrictFunctor g).map
      (tildeMapHom (coneDivisorSectionsCartierEquiv (R := R) hm).toModuleIso.hom)).app ⊤
      (@tilde.toOpen (CommRingCat.of (affineChartRing R Φ.lattice σ.val))
        (ModuleCat.of _ (affineChartRing R Φ.lattice σ.val)) (g ''ᵁ ⊤) 1) =
      tilde.toOpen (Φ.coneDivisorSectionsModuleCat R σ a) (g ''ᵁ ⊤)
        (coneDivisorSectionsCartierEquiv (R := R) hm 1) :=
    TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen _ (g ''ᵁ ⊤) 1
  rw [hru, htsS, hφ, htsT]
  erw [Scheme.Modules.Hom.app_apply, Φ.restrict_tildeToPushforward_app_toOpen R a f]
  have hcon : coneDivisorSectionsRestrictHom R (leOfHom f) a
      (coneDivisorSectionsCartierEquiv (R := R) hm 1) =
      coneDivisorSectionsCartierEquiv (R := R) (fun ρ hρ ↦ hm ρ (hρ.trans (leOfHom f))) 1 :=
    Subtype.ext (by
      erw [coe_coneDivisorSectionsRestrictHom_apply]
      simp only [coe_coneDivisorSectionsCartierEquiv, map_one, one_mul])
  rw [hcon]
  have hres := ConcreteCategory.congr_hom (tilde.toOpen_res
    (Φ.coneDivisorSectionsModuleCat R τ a) ⊤ (g ⁻¹ᵁ (g ''ᵁ ⊤)) (homOfLE le_top))
    (coneDivisorSectionsCartierEquiv (R := R) (fun ρ hρ ↦ hm ρ (hρ.trans (leOfHom f))) 1)
  erw [ConcreteCategory.comp_apply] at hres
  erw [← hres, ← Functor.map_comp_apply,
    Subsingleton.elim ((homOfLE le_top).op ≫ (eqToHom (g.preimage_image_eq ⊤).symm).op)
      (𝟙 (Opposite.op (⊤ : (affineChart R Φ.lattice τ).Opens))),
    CategoryTheory.Functor.map_id, ConcreteCategory.id_apply,
    TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen]
  rfl

/-- Restricting a chart trivialization from `σ` to a face `τ ≤ σ` gives the chart trivialization
on `τ` associated to the same character `m`. -/
theorem divisorSheafChartTrivializationRestrict_eq {σ τ : Φ.cones} {a : Φ.Ray → ℤ} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ) (f : τ ⟶ σ) :
    Φ.divisorSheafChartTrivializationRestrict R hm f =
      Φ.divisorSheafChartTrivialization R (fun ρ hρ ↦ hm ρ (hρ.trans (leOfHom f))) := by
  ext1
  have := isOpenImmersion_specMap_chartRestrictRingHom R (leOfHom f)
  have : IsOpenImmersion (Spec.map (chartRestrictRingHom R (leOfHom f)) ≫ Φ.affineChartι R σ) :=
    IsOpenImmersion.comp _ _
  rw [← cancel_mono (Φ.restrictDivisorSheafIso R a τ).hom,
    Φ.divisorSheafChartTrivialization_hom_comp_restrict_eq R]
  dsimp only [divisorSheafChartTrivializationRestrict, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom]
  simp only [Category.assoc]
  rw [restrictDivisorSheafIso_comp_face R a f, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc,
    Φ.divisorSheafChartTrivialization_hom_comp_restrict_eq R]
  exact Φ.restrict_tildeCartier_eq R hm f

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
  have hm' : ∀ ρ : Φ.Ray, ρ.toCone ≤ δ → m ρ.primitiveGenerator = -a ρ :=
    fun ρ hρ ↦ hm ρ (hρ.trans (hδ.trans inf_le_left))
  have hn' : ∀ ρ : Φ.Ray, ρ.toCone ≤ δ → n ρ.primitiveGenerator = -a ρ :=
    fun ρ hρ ↦ hn ρ (hρ.trans (hδ.trans inf_le_right))
  rw [divisorSheafChartTrivializationRestrict_eq R hm,
    divisorSheafChartTrivializationRestrict_eq R hn]
  have key : (Φ.divisorSheafChartTrivialization R hm').hom ≫
        (Φ.restrictDivisorSheafIso R a δ).hom =
      (tildeSelfUnit _).inv ≫
        tildeMapHom (ModuleCat.ofHom (LinearMap.mulLeft (affineChartRing R Φ.lattice δ.val)
          ((chartRestrictRingHom R hδ).hom
            (cartierTransitionUnit R hm hn : affineChartRing R Φ.lattice (σ ⊓ τ).val)))) ≫
        (tildeSelfUnit _).hom ≫
        (Φ.divisorSheafChartTrivialization R hn').hom ≫
        (Φ.restrictDivisorSheafIso R a δ).hom := by
    rw [Φ.divisorSheafChartTrivialization_hom_comp_restrict_eq R hm',
      Φ.divisorSheafChartTrivialization_hom_comp_restrict_eq R hn']
    refine tilde_unit_hom_ext_one (A := CommRingCat.of (affineChartRing R Φ.lattice δ.val)) ?_
    simp only [Scheme.Modules.Hom.comp_app]
    erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    have hts1 : (tildeSelfUnit (CommRingCat.of (affineChartRing R Φ.lattice δ.val))).inv.app ⊤
        (1 : Γ(affineChart R Φ.lattice δ, ⊤)) =
        tilde.toOpen (ModuleCat.of _ _) ⊤ 1 := (tilde_toOpen_one _ ⊤).symm
    have hts2 : ∀ y, (tildeSelfUnit (CommRingCat.of (affineChartRing R Φ.lattice δ.val))).inv.app ⊤
        ((tildeSelfUnit (CommRingCat.of (affineChartRing R Φ.lattice δ.val))).hom.app ⊤ y) = y :=
      fun _ ↦ rfl
    erw [hts1, TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen,
      TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen, hts2,
      TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen]
    refine congrArg (tilde.toOpen _ ⊤) (Subtype.ext ?_)
    simp only [LinearEquiv.toModuleIso_hom, LinearEquiv.coe_toLinearMap, ModuleCat.hom_ofHom,
      LinearMap.mulLeft_apply, mul_one]
    rw [coe_coneDivisorSectionsCartierEquiv, coe_coneDivisorSectionsCartierEquiv, map_one, one_mul,
      mapDomainRingHom_apply]
    erw [mapDomain_chartRestrictRingHom]
    rw [mapDomain_cartierTransitionUnit, AddMonoidAlgebra.single_mul_single, one_mul,
      sub_add_cancel]
  change _ = (tildeSelfUnit _).inv ≫ tildeMapHom _ ≫ (tildeSelfUnit _).hom
  rw [Iso.comp_inv_eq, ← cancel_mono (Φ.restrictDivisorSheafIso R a δ).hom]
  simpa only [Category.assoc] using key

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

end Invertibility

section ZeroDivisor

variable (R : Type u) [CommRing R] {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i)

private def zeroChartIso (σ : Φ.cones) :
    (𝟙_ (affineChart R Φ.lattice σ).Modules) ≅ tilde (Φ.coneDivisorSectionsModuleCat R σ 0) :=
  (tildeSelfUnit _).symm ≪≫
    tildeMapIso
      (coneDivisorSectionsCartierEquiv (R := R) (a := 0) (m := 0) (fun _ _ ↦ rfl)).toModuleIso

private theorem zeroChartIso_hom (σ : Φ.cones) :
    (zeroChartIso R Φ σ).hom =
      (tildeSelfUnit (CommRingCat.of (affineChartRing R Φ.lattice σ.val))).inv ≫
        tildeMapHom
          (coneDivisorSectionsCartierEquiv (R := R) (a := 0) (m := 0)
            (fun _ _ ↦ rfl)).toModuleIso.hom :=
  rfl

private theorem zeroChartIso_hom_app_one (ρ : Φ.cones)
    (V : (affineChart R Φ.lattice ρ).Opens) :
    ((zeroChartIso R Φ ρ).hom).app V (1 : Γ(affineChart R Φ.lattice ρ, V)) =
      tilde.toOpen (Φ.coneDivisorSectionsModuleCat R ρ 0) V
        (coneDivisorSectionsCartierEquiv (R := R) (a := 0) (m := 0) (fun _ _ ↦ rfl) 1) := by
  rw [← tilde_toOpen_one (CommRingCat.of (affineChartRing R Φ.lattice ρ.val)) V]
  exact TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen _ V 1

private theorem zeroChart_transition_toOpen {τ σ : Φ.cones} (f : τ ⟶ σ)
    (U : (colimit (Φ.affineChartDiagram R)).Opens) :
    ((Φ.divisorSheafGlueData R 0).transition f).app U
        (tilde.toOpen (Φ.coneDivisorSectionsModuleCat R σ 0)
          (colimit.ι (Φ.affineChartDiagram R) σ ⁻¹ᵁ U)
          (coneDivisorSectionsCartierEquiv (R := R) (a := 0) (m := 0) (fun _ _ ↦ rfl) 1)) =
      tilde.toOpen (Φ.coneDivisorSectionsModuleCat R τ 0)
        (colimit.ι (Φ.affineChartDiagram R) τ ⁻¹ᵁ U)
        (coneDivisorSectionsCartierEquiv (R := R) (a := 0) (m := 0) (fun _ _ ↦ rfl) 1) := by
  erw [(Φ.divisorSheafGlueData R 0).transition_app_apply f U]
  erw [Φ.divisorSheafGlueData_map_toOpen R 0 f (colimit.ι (Φ.affineChartDiagram R) σ ⁻¹ᵁ U)
    (coneDivisorSectionsCartierEquiv (R := R) (a := 0) (m := 0) (fun _ _ ↦ rfl) 1)]
  have hsub : coneDivisorSectionsRestrictHom R (leOfHom f) 0
      (coneDivisorSectionsCartierEquiv (R := R) (a := 0) (m := 0) (fun _ _ ↦ rfl) 1) =
      coneDivisorSectionsCartierEquiv (R := R) (a := 0) (m := 0) (fun _ _ ↦ rfl) 1 :=
    Subtype.ext (by
      erw [coe_coneDivisorSectionsRestrictHom_apply]
      simp only [coe_coneDivisorSectionsCartierEquiv, map_one, one_mul])
  have hres := ConcreteCategory.congr_hom (tilde.toOpen_res
    (Φ.coneDivisorSectionsModuleCat R τ 0)
    ((Φ.affineChartDiagram R).map f ⁻¹ᵁ (colimit.ι (Φ.affineChartDiagram R) σ ⁻¹ᵁ U))
    (colimit.ι (Φ.affineChartDiagram R) τ ⁻¹ᵁ U)
    (eqToHom (by rw [← colimit.w (Φ.affineChartDiagram R) f]; rfl)))
    (coneDivisorSectionsCartierEquiv (R := R) (a := 0) (m := 0) (fun _ _ ↦ rfl) 1)
  erw [ConcreteCategory.comp_apply] at hres
  rw [hsub]
  exact hres

private theorem zeroChart_compat {τ σ : Φ.cones} (f : τ ⟶ σ) :
    (unitToPushforward (Φ.affineChartι R σ) ≫
        (Scheme.Modules.pushforward (Φ.affineChartι R σ)).map (zeroChartIso R Φ σ).hom) ≫
      (Φ.divisorSheafGlueData R 0).transition f =
    unitToPushforward (Φ.affineChartι R τ) ≫
      (Scheme.Modules.pushforward (Φ.affineChartι R τ)).map (zeroChartIso R Φ τ).hom := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun r ↦ ?_
  refine unit_app_eq_of_one (X := colimit (Φ.affineChartDiagram R)) U ?_ r
  have hchart (ρ : Φ.cones) :
      ((zeroChartIso R Φ ρ).hom).app (Φ.affineChartι R ρ ⁻¹ᵁ U) ((Φ.affineChartι R ρ).app U 1) =
        tilde.toOpen (Φ.coneDivisorSectionsModuleCat R ρ 0) (Φ.affineChartι R ρ ⁻¹ᵁ U)
          (coneDivisorSectionsCartierEquiv (R := R) (a := 0) (m := 0) (fun _ _ ↦ rfl) 1) := by
    rw [map_one]
    exact zeroChartIso_hom_app_one R Φ ρ (Φ.affineChartι R ρ ⁻¹ᵁ U)
  have hL : (((unitToPushforward (Φ.affineChartι R σ) ≫
      (Scheme.Modules.pushforward (Φ.affineChartι R σ)).map (zeroChartIso R Φ σ).hom) ≫
      (Φ.divisorSheafGlueData R 0).transition f).app U)
      (1 : Γ(colimit (Φ.affineChartDiagram R), U)) =
      ((Φ.divisorSheafGlueData R 0).transition f).app U
        ((zeroChartIso R Φ σ).hom.app (Φ.affineChartι R σ ⁻¹ᵁ U) ((Φ.affineChartι R σ).app U 1)) :=
    comp_pushforward_unit_app_one (Φ.affineChartι R σ) (zeroChartIso R Φ σ).hom
      ((Φ.divisorSheafGlueData R 0).transition f) U
  have hR : ((unitToPushforward (Φ.affineChartι R τ) ≫
      (Scheme.Modules.pushforward (Φ.affineChartι R τ)).map (zeroChartIso R Φ τ).hom).app U)
      (1 : Γ(colimit (Φ.affineChartDiagram R), U)) =
      (zeroChartIso R Φ τ).hom.app (Φ.affineChartι R τ ⁻¹ᵁ U) ((Φ.affineChartι R τ).app U 1) :=
    unit_pushforward_map_app_one (Φ.affineChartι R τ) (zeroChartIso R Φ τ).hom U
  refine hL.trans (Eq.trans ?_ hR.symm)
  rw [hchart σ, hchart τ]
  exact zeroChart_transition_toOpen R Φ f U

/-- The canonical morphism `𝒪_{X_{Φ,R}} ⟶ O(0)` induced on each chart by character `0`. -/
def divisorSheafZeroHom : (𝟙_ (Φ.finiteFanScheme R).Modules) ⟶ Φ.divisorSheaf R 0 :=
  (Φ.divisorSheafGlueData R 0).lift
    (fun σ ↦ unitToPushforward (Φ.affineChartι R σ) ≫
      (Scheme.Modules.pushforward (Φ.affineChartι R σ)).map (zeroChartIso R Φ σ).hom)
    (fun f ↦ zeroChart_compat R Φ f)

private theorem divisorSheafZeroHom_comp_π (σ : Φ.cones) :
    Φ.divisorSheafZeroHom R ≫ Φ.divisorSheafπ R σ 0 =
      unitToPushforward (Φ.affineChartι R σ) ≫
        (Scheme.Modules.pushforward (Φ.affineChartι R σ)).map (zeroChartIso R Φ σ).hom := by
  dsimp only [divisorSheafZeroHom, divisorSheafπ]
  apply (Φ.divisorSheafGlueData R 0).lift_π

private theorem restrict_divisorSheafZeroHom_comp (σ : Φ.cones) :
    (restrictTensorUnitIso (Φ.affineChartι R σ)).inv ≫
        (Scheme.Modules.restrictFunctor (Φ.affineChartι R σ)).map (Φ.divisorSheafZeroHom R) ≫
        (Φ.restrictDivisorSheafIso R 0 σ).hom =
      (zeroChartIso R Φ σ).hom := by
  rw [Φ.restrictDivisorSheafIso_hom_eq R σ 0]
  have hnat := (Scheme.Modules.restrictFunctorIsoPullback (Φ.affineChartι R σ)).hom.naturality
    (Φ.divisorSheafZeroHom R)
  rw [reassoc_of% hnat, ← Adjunction.homEquiv_naturality_left_symm,
    Φ.divisorSheafZeroHom_comp_π R σ, Adjunction.homEquiv_naturality_right_symm,
    homEquiv_symm_unitToPushforward,
    ← Category.assoc ((Scheme.Modules.restrictFunctorIsoPullback (Φ.affineChartι R σ)).hom.app _),
    Scheme.Modules.restrictFunctorIsoPullback_unit]
  dsimp only [restrictTensorUnitIso]
  exact Iso.inv_hom_id_assoc _ _

instance isIso_divisorSheafZeroHom : IsIso (Φ.divisorSheafZeroHom R) := by
  have hcov : TopologicalSpace.IsOpenCover fun σ ↦ (Φ.affineChartι R σ).opensRange :=
    TopologicalSpace.IsOpenCover.mk (top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2
      (by obtain ⟨σ, y, rfl⟩ := Φ.exists_affineChartι_apply_eq R x; exact ⟨σ, y, rfl⟩))
  rw [Scheme.Modules.isIso_iff_of_isOpenCover_opensRange (Φ.affineChartι R) hcov]
  intro σ
  let e : (𝟙_ (Φ.finiteFanScheme R).Modules).restrict (Φ.affineChartι R σ) ≅
      (Φ.divisorSheaf R 0).restrict (Φ.affineChartι R σ) :=
    restrictTensorUnitIso (Φ.affineChartι R σ) ≪≫ zeroChartIso R Φ σ ≪≫
      (Φ.restrictDivisorSheafIso R 0 σ).symm
  have hres : (Scheme.Modules.restrictFunctor (Φ.affineChartι R σ)).map
      (Φ.divisorSheafZeroHom R) = e.hom := by
    rw [← cancel_mono (Φ.restrictDivisorSheafIso R 0 σ).hom,
      ← cancel_epi (restrictTensorUnitIso (Φ.affineChartι R σ)).inv,
      Φ.restrict_divisorSheafZeroHom_comp R σ]
    dsimp only [e]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [Iso.inv_hom_id_assoc]
    erw [Iso.inv_hom_id, Category.comp_id]
  have hiso : IsIso ((Scheme.Modules.restrictFunctor (Φ.affineChartι R σ)).map
      (Φ.divisorSheafZeroHom R)) := hres ▸ e.isIso_hom
  have hpb : (Scheme.Modules.pullback (Φ.affineChartι R σ)).map (Φ.divisorSheafZeroHom R) =
      ((Scheme.Modules.restrictFunctorIsoPullback (Φ.affineChartι R σ)).inv.app _) ≫
        (Scheme.Modules.restrictFunctor (Φ.affineChartι R σ)).map (Φ.divisorSheafZeroHom R) ≫
        ((Scheme.Modules.restrictFunctorIsoPullback (Φ.affineChartι R σ)).hom.app _) := by
    rw [← NatTrans.naturality_assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [hpb]; exact inferInstance

/-- **Global triviality for the zero divisor**: `𝒪_{X_{Φ,R}} ≅ O(0)` over any coefficient ring
`R`, without regularity assumptions. -/
def divisorSheafZeroIso : (𝟙_ (Φ.finiteFanScheme R).Modules) ≅ Φ.divisorSheaf R 0 :=
  asIso (Φ.divisorSheafZeroHom R)

/-- Restricting the global trivialization `𝒪_{X_{Φ,R}} ≅ O(0)` to any affine chart `U_σ` gives the
canonical chart trivialization for character `0`. -/
theorem restrict_divisorSheafZeroIso_hom (σ : Φ.cones) :
    (Scheme.Modules.restrictUnitIso (Φ.affineChartι R σ)).inv ≫
        (Scheme.Modules.restrictFunctor (Φ.affineChartι R σ)).map (Φ.divisorSheafZeroIso R).hom =
      (Φ.divisorSheafChartTrivialization R (a := 0) (m := 0) (fun _ _ ↦ rfl)).hom := by
  dsimp only [divisorSheafZeroIso, asIso_hom]
  change (restrictTensorUnitIso (Φ.affineChartι R σ)).inv ≫
      (Scheme.Modules.restrictFunctor (Φ.affineChartι R σ)).map (Φ.divisorSheafZeroHom R) = _
  rw [← cancel_mono (Φ.restrictDivisorSheafIso R 0 σ).hom, Category.assoc,
    Φ.divisorSheafChartTrivialization_hom_comp_restrict_eq R,
    Φ.restrict_divisorSheafZeroHom_comp R σ, zeroChartIso_hom]

end ZeroDivisor

end TauCeti.Toric.Fan
