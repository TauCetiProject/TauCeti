/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Topology.Sheaves.CommRingCat
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Stalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pushforward.Stalk
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Stalk
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType

/-!
# Module structures on scheme-module stalks

The stalk of an `𝒪_X`-module carries the action of the original commutative local ring
`𝒪_{X,x}`. This exposes Mathlib's presheaf stalk action through the scheme-module presentation.
For the unit module, `unitStalkLinearEquiv` identifies this module with the local ring.
For a finite-type module, its stalk is finite over the local ring.
If the germ of a section `m` at `x` is a multiple of the germ of a section `s`, then `m` is a
multiple of `s` on some neighbourhood of `x`
(`AlgebraicGeometry.Scheme.Modules.exists_smul_map_eq_map_of_smul_germ_eq`).

For a point `x` of an open `U`, the stalk `M_x` is also a `Γ(X, U)`-module through the germ map
`Γ(X, U) ⟶ 𝒪_{X,x}` (`AlgebraicGeometry.Scheme.Modules.moduleSectionStalk`), and the germ map
`Γ(M, U) → M_x` is `Γ(X, U)`-linear (`AlgebraicGeometry.Scheme.Modules.germₗ`).

A morphism `φ : M ⟶ N` of `𝒪_X`-modules induces, at every point `x`, an `𝒪_{X,x}`-linear map of
stalks `M_x → N_x` sending the germ of a section `m` to the germ of `φ m`
(`AlgebraicGeometry.Scheme.Modules.Hom.stalkₗ`); it agrees with the generic stalk map of
presheaves of modules (`AlgebraicGeometry.Scheme.Modules.Hom.stalkₗ_eq_stalkMapCommRing`). An
epimorphism of `𝒪_X`-modules is surjective on every stalk
(`AlgebraicGeometry.Scheme.Modules.Hom.stalkₗ_surjective_of_epi`), and morphisms that agree on all
stalks are equal (`AlgebraicGeometry.Scheme.Modules.hom_ext_of_stalkₗ`). Forgetting the
module structures, the stalk at `x` of the underlying abelian sheaf is the functor
`AlgebraicGeometry.Scheme.Modules.stalkFunctor x`.

A morphism of `𝒪_X`-modules which is surjective on sections over every open contained in `U` has
a cokernel with zero stalks at the points of `U`
(`AlgebraicGeometry.Scheme.Modules.Hom.subsingleton_stalk_cokernel_of_surjective_app`).

Direct and inverse images of modules along a morphism of schemes `f` are those along the morphism of
ringed spaces `f.toRingCatSheafHom`, whose stalk maps are the maps of local rings `f.stalkMap x`
(`AlgebraicGeometry.Scheme.Hom.ringStalkMap_toRingCatSheafHom`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

/-- The stalk maps of a morphism of schemes, viewed as a morphism of ringed spaces through
`Scheme.Hom.toRingCatSheafHom`, are its stalk maps `Scheme.Hom.stalkMap`. -/
@[simp]
lemma ringStalkMap_toRingCatSheafHom {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    TauCeti.SheafOfModules.ringStalkMap f.toRingCatSheafHom x = f.stalkMap x := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hx ↦ ?_
  ext r
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, TauCeti.SheafOfModules.ringStalkMap_germ]
  exact (f.germ_stalkMap_apply U x hx r).symm

/-- If the maps of local rings of `f` are surjective, for instance if `f` is a preimmersion, so are
the stalk maps of `f` viewed as a morphism of ringed spaces. -/
theorem ringStalkMap_surjective {X Y : Scheme.{u}} (f : X ⟶ Y) [SurjectiveOnStalks f] (x : X) :
    Function.Surjective (TauCeti.SheafOfModules.ringStalkMap f.toRingCatSheafHom x) := by
  rw [ringStalkMap_toRingCatSheafHom]
  exact f.stalkMap_surjective x

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) (x : X)

/-- The stalk of a scheme module is a module over the scheme's commutative local ring. -/
instance stalkModule : Module (X.presheaf.stalk x) (M.presheaf.stalk x) :=
  let Q : _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat.{u}) := M.val
  inferInstanceAs (Module (X.presheaf.stalk x)
    (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X.toTopCat) Q.presheaf x))

/-- Every stalk of a finite-type `𝒪_X`-module is finite over `𝒪_{X,x}`. -/
instance finite_stalk [M.IsFiniteType] : Module.Finite (X.presheaf.stalk x) (M.presheaf.stalk x) :=
  SheafOfModules.finite_stalk (R := X.sheaf) M x

/-- The module germ of a scalar multiple is the local-ring germ acting on the module germ. -/
theorem germ_smul (U : X.Opens) (hx : x ∈ U) (r : Γ(X, U)) (m : Γ(M, U)) :
    M.presheaf.germ U x hx (r • m) =
      X.presheaf.germ U x hx r • M.presheaf.germ U x hx m :=
  M.val.germ_smul (R := X.presheaf) x U hx r m

variable {x} in
/-- Let `s` and `m` be sections of `M` over neighbourhoods `U` and `U'` of a point `x`. If the germ
of `m` at `x` is a multiple of the germ of `s`, then on some open neighbourhood `V` of `x` inside
`U` and `U'` the restriction of `m` is a multiple of the restriction of `s`. -/
theorem exists_smul_map_eq_map_of_smul_germ_eq {U U' : X.Opens} (hx : x ∈ U) (hx' : x ∈ U')
    {s : Γ(M, U)} {m : Γ(M, U')} {a : X.presheaf.stalk x}
    (h : a • M.presheaf.germ U x hx s = M.presheaf.germ U' x hx' m) :
    ∃ (V : X.Opens) (hU : V ≤ U) (hU' : V ≤ U') (_ : x ∈ V) (r : Γ(X, V)),
      r • M.presheaf.map (homOfLE hU).op s = M.presheaf.map (homOfLE hU').op m := by
  obtain ⟨V, hU, hU', hxV, r, hr⟩ := PresheafOfModules.exists_forall_germ_eq_linearCombination
    (S := X.presheaf) x M.val hx hx' (fun _ : Unit ↦ s) (fun _ : Unit ↦ m) fun _ ↦ by
      rw [Set.range_const]
      exact Submodule.mem_span_singleton.mpr ⟨a, h⟩
  refine ⟨V, hU, hU', hxV, r () (), TopCat.Presheaf.section_ext
    ⟨M.presheaf, M.isSheaf⟩ V _ _ fun y hy ↦ ?_⟩
  have h' := hr y hy ()
  rw [Fintype.linearCombination_apply, Fintype.sum_unique] at h'
  exact (M.germ_smul y V hy _ _).trans ((congrArg _ (M.presheaf.germ_res_apply _ y hy s)).trans
    (h'.symm.trans (M.presheaf.germ_res_apply _ y hy m).symm))

/-- The stalk of the structure sheaf as a module is the local ring of the scheme.

Typeclass search does not synthesize the unit presheaf's \`stalkModule\` action in this
specialization, so the result supplies that action explicitly. -/
def unitStalkLinearEquiv (x : X) :
    @LinearEquiv (X.presheaf.stalk x) (X.presheaf.stalk x) inferInstance inferInstance
      (RingHom.id _) (RingHom.id _) inferInstance inferInstance (X.presheaf.stalk x)
      ((presheaf (SheafOfModules.unit X.ringCatSheaf : X.Modules)).stalk x)
      inferInstance inferInstance inferInstance
      (stalkModule (SheafOfModules.unit X.ringCatSheaf : X.Modules) x) :=
  -- `(SheafOfModules.unit _).val` is the unit presheaf of modules by definition
  PresheafOfModules.unitStalkLinearEquivCommRing x X.presheaf

/-- The unit stalk equivalence sends a ring germ to the same germ in the unit module. -/
@[simp]
theorem unitStalkLinearEquiv_germ (U : X.Opens) (hx : x ∈ U) (r : Γ(X, U)) :
    unitStalkLinearEquiv x (X.presheaf.germ U x hx r) =
      (presheaf (SheafOfModules.unit X.ringCatSheaf : X.Modules)).germ U x hx r :=
  PresheafOfModules.unitStalkLinearEquivCommRing_germ x X.presheaf U hx r

/-- The inverse unit stalk equivalence sends a unit-module germ to the same ring germ. -/
@[simp]
theorem unitStalkLinearEquiv_symm_germ (U : X.Opens) (hx : x ∈ U) (r : Γ(X, U)) :
    (unitStalkLinearEquiv x).symm
        ((presheaf (SheafOfModules.unit X.ringCatSheaf : X.Modules)).germ U x hx r) =
      X.presheaf.germ U x hx r := by
  rw [← unitStalkLinearEquiv_germ, LinearEquiv.symm_apply_apply]

section Section

variable {U : X.Opens} (x : U)

/-- For a point `x` of an open `U`, the stalk `M_x` is a `Γ(X, U)`-module through the germ map
`Γ(X, U) ⟶ 𝒪_{X,x}`, which is Mathlib's algebra structure
`TopCat.Presheaf.algebra_section_stalk`. -/
instance moduleSectionStalk : Module Γ(X, U) (M.presheaf.stalk x) :=
  Module.compHom _ (algebraMap Γ(X, U) (X.presheaf.stalk x))

/-- The `Γ(X, U)`-module structure on `M_x` factors through the local ring `𝒪_{X,x}`. -/
instance isScalarTower_sectionStalk :
    IsScalarTower Γ(X, U) (X.presheaf.stalk x) (M.presheaf.stalk x) :=
  IsScalarTower.of_compHom _ _ _

/-- A function `r` on `U` acts on the stalk `M_x` through its germ at `x`. -/
lemma section_smul_stalk_def (r : Γ(X, U)) (m : M.presheaf.stalk x) :
    r • m = X.presheaf.germ U x x.property r • m :=
  (rfl)

/-- The germ map `Γ(M, U) → M_x` at a point `x` of `U`, as a `Γ(X, U)`-linear map. This is the
linear form of `PresheafOfModules.germSemilinear`, which is semilinear along
`Γ(X, U) ⟶ 𝒪_{X,x}`; localization of modules is phrased for linear maps. -/
def germₗ : Γ(M, U) →ₗ[Γ(X, U)] M.presheaf.stalk x where
  toFun := M.presheaf.germ U x x.property
  map_add' := map_add _
  map_smul' r m := M.germ_smul x U x.property r m

@[simp]
lemma germₗ_apply (m : Γ(M, U)) : M.germₗ x m = M.presheaf.germ U x x.property m :=
  (rfl)

end Section

/-- If a morphism of `𝒪_X`-modules is surjective on sections over every open contained in `U`, its
cokernel has zero stalks at the points of `U`. -/
theorem Hom.subsingleton_stalk_cokernel_of_surjective_app {X : Scheme.{u}} {M N : X.Modules}
    (φ : M ⟶ N) {U : X.Opens} {x : X} (hx : x ∈ U)
    (hφ : ∀ W ≤ U, Function.Surjective (φ.app W)) :
    Subsingleton ((cokernel φ).presheaf.stalk x) := by
  refine subsingleton_of_forall_eq 0 fun a ↦ ?_
  obtain ⟨W, hxW, τ, rfl⟩ := (cokernel φ).presheaf.exists_germ_eq a
  -- The cokernel map is locally surjective, so near `x` the section `τ` lifts to `N`.
  let F := TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X
  have : Sheaf.IsLocallySurjective (F.map (cokernel.π φ)) :=
    (Sheaf.isLocallySurjective_iff_epi' (φ := _)).mpr inferInstance
  obtain ⟨V, j, ⟨m, hm⟩, hxV⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology X)
    (F.map (cokernel.π φ)).hom τ x hxW
  -- On `V ⊓ U` the lift is in the image of `φ`, so `τ` vanishes there.
  let k : V ⊓ U ⟶ V := homOfLE inf_le_left
  obtain ⟨b, hb⟩ := hφ (V ⊓ U) inf_le_right (N.presheaf.map k.op m)
  have hzero : (cokernel φ).presheaf.map (k ≫ j).op τ = 0 := by
    have hnat : (cokernel.π φ).app (V ⊓ U) (N.presheaf.map k.op m) =
        (cokernel φ).presheaf.map k.op ((cokernel.π φ).app V m) :=
      (cokernel.π φ).mapPresheaf.naturality_apply k.op m
    have hcomp : (cokernel.π φ).app (V ⊓ U) (φ.app (V ⊓ U) b) = 0 := by
      rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, cokernel.condition]
      simp
    rw [← hb, hcomp] at hnat
    -- `hm` says that the lift `m` maps to the restriction of `τ` to `V`.
    have hm' : (cokernel.π φ).app V m = (cokernel φ).presheaf.map j.op τ := hm
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ← hm', ← hnat]
  rw [← (cokernel φ).presheaf.germ_res_apply (k ≫ j) x ⟨hxV, hx⟩, hzero, map_zero]

/-- The stalk at `x` of the underlying sheaf of abelian groups, as a functor on `𝒪_X`-modules. -/
abbrev stalkFunctor : X.Modules ⥤ AddCommGrpCat.{u} :=
  TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X ⋙
    TopCat.Sheaf.forget AddCommGrpCat.{u} X.toTopCat ⋙
      TopCat.Presheaf.stalkFunctor (X := X.toTopCat) AddCommGrpCat.{u} x

/-- The value of `stalkFunctor x` at `M` is the stalk at `x` of the underlying abelian presheaf. -/
lemma stalkFunctor_obj : (stalkFunctor x).obj M = M.presheaf.stalk x :=
  rfl

variable {M} in
/-- The image of a morphism under `stalkFunctor x` is the stalk map of the underlying morphism of
abelian presheaves. -/
lemma stalkFunctor_map {N : X.Modules} (φ : M ⟶ N) :
    (stalkFunctor x).map φ = (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ.mapPresheaf :=
  rfl

section Hom

variable {M} {N P : X.Modules}

/-- The map on stalks at `x` of a morphism `φ : M ⟶ N` of `𝒪_X`-modules, as an
`𝒪_{X,x}`-linear map `M_x → N_x`. -/
def Hom.stalkₗ (φ : M ⟶ N) (x : X) :
    M.presheaf.stalk x →ₗ[X.presheaf.stalk x] N.presheaf.stalk x where
  toFun := (TopCat.Presheaf.stalkFunctor _ x).map φ.mapPresheaf
  map_add' := map_add _
  map_smul' r m := by
    obtain ⟨U, hxU, a, rfl⟩ := X.presheaf.exists_germ_eq r
    obtain ⟨V, hxV, b, rfl⟩ := M.presheaf.exists_germ_eq m
    have hx : x ∈ U ⊓ V := ⟨hxU, hxV⟩
    rw [← X.presheaf.germ_res_apply (homOfLE inf_le_left) x hx a,
      ← M.presheaf.germ_res_apply (homOfLE inf_le_right) x hx b, ← M.germ_smul, RingHom.id_apply,
      TopCat.Presheaf.stalkFunctor_map_germ_apply, TopCat.Presheaf.stalkFunctor_map_germ_apply,
      mapPresheaf_app, Hom.app_smul, N.germ_smul]

/-- The underlying function of the linear stalk map is the stalk functor applied to the morphism
of underlying presheaves. -/
theorem Hom.coe_stalkₗ (φ : M ⟶ N) (x : X) :
    ⇑(φ.stalkₗ x) = (TopCat.Presheaf.stalkFunctor _ x).map φ.mapPresheaf :=
  (rfl)

/-- The linear stalk map of a morphism of `𝒪_X`-modules is the stalk map of the underlying
morphism of presheaves of modules, linear over the commutative-ring stalk. -/
theorem Hom.stalkₗ_eq_stalkMapCommRing (φ : M ⟶ N) (x : X) :
    φ.stalkₗ x = PresheafOfModules.stalkMapCommRing (S := X.presheaf) x φ.val :=
  LinearMap.coe_injective <|
    (Hom.coe_stalkₗ φ x).trans (PresheafOfModules.coe_stalkMapCommRing x φ.val).symm

/-- The stalk map sends the germ of a section `m` to the germ of `φ m`. -/
@[simp]
theorem Hom.stalkₗ_germ (φ : M ⟶ N) (U : X.Opens) (x : X) (hx : x ∈ U) (m : Γ(M, U)) :
    φ.stalkₗ x (M.presheaf.germ U x hx m) = N.presheaf.germ U x hx (φ.app U m) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx φ.mapPresheaf m

/-- The stalk map of the identity is the identity. -/
@[simp]
theorem Hom.stalkₗ_id (x : X) : (𝟙 M : M ⟶ M).stalkₗ x = LinearMap.id := by
  ext m
  obtain ⟨U, hxU, m, rfl⟩ := M.presheaf.exists_germ_eq m
  simp

/-- The stalk map of the zero morphism is zero. -/
@[simp]
theorem Hom.stalkₗ_zero (x : X) : (0 : M ⟶ N).stalkₗ x = 0 := by
  ext m
  obtain ⟨U, hxU, m, rfl⟩ := M.presheaf.exists_germ_eq m
  simp

/-- The stalk map of a sum of morphisms is the sum of the stalk maps. -/
@[simp]
theorem Hom.stalkₗ_add (φ ψ : M ⟶ N) (x : X) :
    (φ + ψ).stalkₗ x = φ.stalkₗ x + ψ.stalkₗ x := by
  ext m
  obtain ⟨U, hxU, m, rfl⟩ := M.presheaf.exists_germ_eq m
  simp

/-- The stalk map of a composite is the composite of the stalk maps. -/
@[simp]
theorem Hom.stalkₗ_comp (φ : M ⟶ N) (ψ : N ⟶ P) (x : X) :
    (φ ≫ ψ).stalkₗ x = ψ.stalkₗ x ∘ₗ φ.stalkₗ x := by
  ext m
  obtain ⟨U, hxU, m, rfl⟩ := M.presheaf.exists_germ_eq m
  simp

/-- An epimorphism of `𝒪_X`-modules is surjective on every stalk. -/
theorem Hom.stalkₗ_surjective_of_epi (φ : M ⟶ N) [Epi φ] (x : X) :
    Function.Surjective (φ.stalkₗ x) := by
  rw [Hom.stalkₗ_eq_stalkMapCommRing]
  -- By definition, `X.Modules` is the category of sheaves of modules over `X.ringCatSheaf`.
  have : Epi (C := SheafOfModules X.ringCatSheaf) φ := ‹Epi φ›
  exact SheafOfModules.stalkMapCommRing_surjective_of_epi φ x

/-- Morphisms of `𝒪_X`-modules that agree on all stalks are equal. -/
theorem hom_ext_of_stalkₗ {φ ψ : M ⟶ N} (h : ∀ x, φ.stalkₗ x = ψ.stalkₗ x) : φ = ψ := by
  ext U s
  refine TopCat.Presheaf.section_ext ⟨N.presheaf, N.isSheaf⟩ U _ _ fun x hx ↦ ?_
  simpa only [Hom.stalkₗ_germ] using LinearMap.congr_fun (h x) (M.presheaf.germ U x hx s)

end Hom

end AlgebraicGeometry.Scheme.Modules
