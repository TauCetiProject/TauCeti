/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Basic
public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.ThickeningIdeal

/-!
# Ideal sheaves and ideals of definition of a formal scheme

An ideal sheaf on a formal scheme `X` (`TauCeti.FormalScheme.IdealSheafData`) is a subsheaf of
`O_X`-modules of the structure sheaf `O_X`. Its ideals of sections, products and powers are those
of `SheafOfModules.Submodule.sections` and of the commutative monoid of ideal sheaves; a power
`𝒥 ^ n` has as sections the sections lying locally in the `n`-th powers of the ideals of sections.

A morphism `f : X ⟶ Y` of formal schemes moves ideal sheaves in both directions:

* `IdealSheafData.ker f` is the kernel of the structure-sheaf map `O_Y → f_* O_X`;
* `IdealSheafData.extension 𝒥 f` is the extension `𝒥 · O_X` of an ideal sheaf `𝒥` on `Y`: the
  smallest ideal sheaf on `X` containing the images of the local sections of `𝒥`
  (`extension_le_iff`);
* `IdealSheafData.contraction 𝒦 f` is the ideal sheaf on `Y` of the sections whose images lie in
  an ideal sheaf `𝒦` on `X` (`mem_contraction_sections_iff`).

Extension is left adjoint to contraction (`gc_extension_contraction`), the contraction of the zero
ideal sheaf is the kernel (`contraction_bot`), and both are functorial (`extension_comp`,
`contraction_comp`). These are the formal-scheme analogues of Mathlib's
`AlgebraicGeometry.Scheme.IdealSheafData.comap` and `AlgebraicGeometry.Scheme.IdealSheafData.map`.

An ideal sheaf `𝒥` is an ideal of definition (`IdealSheafData.IsIdealOfDefinition`) if every point
lies in an open formal spectrum `Spf A` on which the extension of `𝒥` is the ideal sheaf `J^Δ` of an
ideal of definition `J` of `A`, that is, the kernel of the projection onto the structure sheaf of
`Spec (A ⧸ J)` (`TauCeti.FormalScheme.Spf.idealSheaf`). On `Spf A` every such `J^Δ` is an ideal of
definition (`isIdealOfDefinition_idealSheaf`), the zero ideal sheaf is an ideal of definition of
every ordinary scheme (`AlgebraicGeometry.Scheme.isIdealOfDefinition_bot_toFormalScheme`), and the
unit ideal sheaf is never one on a nonempty formal scheme (`not_isIdealOfDefinition_top`).
Ideals of definition are the input for the thickenings `(X, O_X / 𝒥 ^ (n + 1))` of a formal
scheme.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. 0, 4.3.1–4.3.2, and
  Ch. I, 10.3.4 and 10.5.1.
* K. Fujiwara and F. Kato, *Foundations of Rigid Geometry I*, Ch. I, 1.1.19–1.1.20.
-/

public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open TauCeti.SheafOfModules

universe u

namespace TauCeti.FormalScheme

/-- An ideal sheaf on a formal scheme `X`: a subsheaf of `O_X`-modules of the structure sheaf,
whose sections over an open `U` form an ideal of `Γ(X, U)`
(`SheafOfModules.Submodule.sections`). -/
abbrev IdealSheafData (X : FormalScheme.{u}) : Type u :=
  (_root_.SheafOfModules.unit (ringCatSheaf X.sheaf)).Submodule

namespace IdealSheafData

open _root_.SheafOfModules.Submodule

variable {X Y Z : FormalScheme.{u}}

/-! ### Kernels -/

/-- The kernel of the structure-sheaf map `O_Y → f_* O_X` of a morphism `f : X ⟶ Y`. -/
noncomputable def ker (f : X ⟶ Y) : Y.IdealSheafData :=
  Sheaf.idealKernel (J := Opens.grothendieckTopology Y)
    (⟨f.hom.c⟩ : Y.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat f.hom.base).obj X.sheaf)

/-- A section lies in the kernel of `f` exactly when `f` sends it to zero. -/
theorem mem_ker_sections_iff (f : X ⟶ Y) {U : Opens Y} {s : Y.presheaf.obj (op U)} :
    s ∈ (ker f).sections (op U) ↔ f.hom.c.app (op U) s = 0 := by
  rw [mem_sections (N := ker f), ker, Sheaf.idealKernel_obj (J := Opens.grothendieckTopology Y)]
  exact RingHom.mem_ker

/-- The kernel of an isomorphism, in particular of an identity, is zero. -/
@[simp]
theorem ker_eq_bot_of_isIso (f : X ⟶ Y) [IsIso f] : ker f = ⊥ := by
  -- the sheaf map of an isomorphism of presheafed spaces is an isomorphism
  let F := forgetToLocallyRingedSpace ⋙ LocallyRingedSpace.forgetToSheafedSpace ⋙
    SheafedSpace.forgetToPresheafedSpace
  have : IsIso (F.map f).c := PresheafedSpace.c_isIso_of_iso _
  exact Sheaf.idealKernel_eq_bot_of_injective (J := Opens.grothendieckTopology Y) _ fun U ↦
    have : IsIso ((F.map f).c.app U) := NatIso.isIso_app_of_isIso (F.map f).c U
    (ConcreteCategory.bijective_of_isIso ((F.map f).c.app U)).injective

/-- Every section is killed by a morphism out of the empty formal scheme. -/
@[simp]
theorem ker_eq_top_of_isEmpty (f : X ⟶ Y) [IsEmpty X] : ker f = ⊤ := by
  refine top_le_iff.mp ((le_iff_sections (R := Y.sheaf) (N₁ := ⊤)).mpr fun U s _ ↦
    (mem_ker_sections_iff f).mpr ?_)
  -- the sections of `O_X` over the empty open `f⁻¹ U` form the zero ring
  have h : Subsingleton (X.presheaf.obj (op ((Opens.map f.hom.base).obj U.unop))) :=
    CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty
      (Opens.ext (Set.eq_empty_of_forall_notMem fun x _ ↦ isEmptyElim (α := X) x)))
  exact @Subsingleton.elim _ h _ _

/-! ### Extension of ideal sheaves -/

/-- The ideal of `O_X(V)` generated by the images of the sections of `𝒥` over the opens `U` of `Y`
with `V ⊆ f⁻¹ U`. -/
private noncomputable def extensionIdeal (𝒥 : Y.IdealSheafData) (f : X ⟶ Y)
    (V : (Opens X)ᵒᵖ) : Ideal (X.presheaf.obj V) :=
  ⨆ (U : Opens Y) (h : V.unop ≤ (Opens.map f.hom.base).obj U),
    (𝒥.sections (op U)).map (f.hom.c.app (op U) ≫ X.presheaf.map (homOfLE h).op).hom

private theorem map_extensionIdeal_le (𝒥 : Y.IdealSheafData) (f : X ⟶ Y)
    ⦃V W : (Opens X)ᵒᵖ⦄ (g : V ⟶ W) :
    (extensionIdeal 𝒥 f V).map (X.presheaf.map g).hom ≤ extensionIdeal 𝒥 f W := by
  rw [extensionIdeal, Ideal.map_iSup]
  refine iSup_le fun U ↦ ?_
  rw [Ideal.map_iSup]
  refine iSup_le fun h ↦ ?_
  have h' : W.unop ≤ (Opens.map f.hom.base).obj U := g.unop.le.trans h
  refine le_trans ?_ (le_iSup₂_of_le U h' le_rfl)
  rw [Ideal.map_map, ← CommRingCat.hom_comp, Category.assoc, ← Functor.map_comp]
  rfl

/-- The extension `𝒥 · O_X` of an ideal sheaf `𝒥` on `Y` along a morphism `f : X ⟶ Y`: the
smallest ideal sheaf on `X` containing the images under `f` of the local sections of `𝒥`
(`extension_le_iff`), that is, the ideal sheaf `f⁻¹ 𝒥 · O_X` generated by the inverse image
of `𝒥`. -/
noncomputable def extension (𝒥 : Y.IdealSheafData) (f : X ⟶ Y) : X.IdealSheafData :=
  ofIdeals (R := X.sheaf) (extensionIdeal 𝒥 f) (map_extensionIdeal_le 𝒥 f)

/-- The universal property of the extension: `𝒥 · O_X ⊆ 𝒦` exactly when `f` maps every local
section of `𝒥` into `𝒦`. -/
theorem extension_le_iff {𝒥 : Y.IdealSheafData} {f : X ⟶ Y} {𝒦 : X.IdealSheafData} :
    𝒥.extension f ≤ 𝒦 ↔ ∀ (U : Opens Y), ∀ s ∈ 𝒥.sections (op U),
      f.hom.c.app (op U) s ∈ 𝒦.sections (op ((Opens.map f.hom.base).obj U)) := by
  rw [extension, ofIdeals_le_iff (R := X.sheaf) (N := 𝒦)]
  refine ⟨fun h U s hs ↦ h _ ?_, fun h V ↦ iSup₂_le fun U hU ↦ ?_⟩
  · refine Ideal.mem_iSup_of_mem U (Ideal.mem_iSup_of_mem le_rfl ?_)
    -- restriction along the identity of `f⁻¹ U` is the identity
    have e : X.presheaf.map (homOfLE (le_refl ((Opens.map f.hom.base).obj U))).op = 𝟙 _ :=
      X.presheaf.map_id _
    rw [e]
    -- composing with an identity of `CommRingCat` is definitionally the original map
    exact Ideal.mem_map_of_mem _ hs
  · rw [Ideal.map_le_iff_le_comap]
    intro s hs
    exact 𝒦.map_sections_le (homOfLE hU).op (Ideal.mem_map_of_mem _ (h U s hs))

/-- The image of a local section of `𝒥` lies in the extension `𝒥 · O_X`. -/
theorem map_mem_extension_sections (𝒥 : Y.IdealSheafData) (f : X ⟶ Y) {U : Opens Y}
    {s : Y.presheaf.obj (op U)} (hs : s ∈ 𝒥.sections (op U)) :
    f.hom.c.app (op U) s ∈ (𝒥.extension f).sections (op ((Opens.map f.hom.base).obj U)) :=
  extension_le_iff.mp le_rfl U s hs

/-- The extension of the unit ideal sheaf is the unit ideal sheaf. -/
@[simp]
theorem extension_top (f : X ⟶ Y) : (⊤ : Y.IdealSheafData).extension f = ⊤ := by
  refine top_le_iff.mp ((le_iff_sections (R := X.sheaf) (N₁ := ⊤)).mpr fun V ↦ ?_)
  rw [top_sections (R := X.sheaf), top_le_iff, Ideal.eq_top_iff_one]
  refine le_ofIdeals_sections (R := X.sheaf) (hI := map_extensionIdeal_le ⊤ f) V
    (Ideal.mem_iSup_of_mem ⊤ (Ideal.mem_iSup_of_mem (le_top.trans (Opens.map_top _).ge) ?_))
  rw [← map_one (f.hom.c.app (op ⊤) ≫ X.presheaf.map _).hom]
  refine Ideal.mem_map_of_mem _ ?_
  rw [top_sections (R := Y.sheaf)]
  exact Submodule.mem_top

/-- Extension along the identity does not change an ideal sheaf. -/
@[simp]
theorem extension_id (𝒥 : X.IdealSheafData) : 𝒥.extension (𝟙 X) = 𝒥 :=
  -- the sheaf map of the identity is the identity on sections, by `PresheafedSpace.id_c`
  le_antisymm (extension_le_iff.mpr fun _ _ hs ↦ hs)
    ((le_iff_sections (N₁ := 𝒥)).mpr fun _ _ hs ↦ map_mem_extension_sections 𝒥 (𝟙 X) hs)

/-! ### Contraction of ideal sheaves -/

/-- The contraction of an ideal sheaf `𝒦` on `X` along `f : X ⟶ Y`: the ideal sheaf on `Y` of the
sections whose images under `f` lie in `𝒦` (`mem_contraction_sections_iff`). It is right adjoint
to the extension (`extension_le_iff_le_contraction`). -/
noncomputable def contraction (𝒦 : X.IdealSheafData) (f : X ⟶ Y) : Y.IdealSheafData where
  obj U := Ideal.comap (f.hom.c.app U).hom
    (𝒦.toSubmodule.obj (op ((Opens.map f.hom.base).obj U.unop)))
  map {U V} i s hs := by
    have h : f.hom.c.app V (Y.presheaf.map i s) =
        X.presheaf.map ((Opens.map f.hom.base).map i.unop).op (f.hom.c.app U s) :=
      f.hom.c.naturality_apply i s
    have hV : f.hom.c.app V (Y.presheaf.map i s) ∈
        𝒦.toSubmodule.obj (op ((Opens.map f.hom.base).obj V.unop)) := by
      rw [h]
      exact 𝒦.toSubmodule.map _ hs
    exact hV
  isSheaf U s hs := by
    refine 𝒦.isSheaf (X := op ((Opens.map f.hom.base).obj U.unop)) (f.hom.c.app U s) ?_
    intro x hx
    -- a member `W` of the covering sieve of `s` around `f x` pulls back to a neighbourhood of `x`
    obtain ⟨W, g, hg, hxW⟩ := hs (f.hom.base x) hx
    refine ⟨(Opens.map f.hom.base).obj W, (Opens.map f.hom.base).map g, ?_, hxW⟩
    have h : f.hom.c.app (op W) (Y.presheaf.map g.op s) =
        X.presheaf.map ((Opens.map f.hom.base).map g).op (f.hom.c.app U s) :=
      f.hom.c.naturality_apply g.op s
    have hW : X.presheaf.map ((Opens.map f.hom.base).map g).op (f.hom.c.app U s) ∈
        𝒦.toSubmodule.obj (op ((Opens.map f.hom.base).obj W)) := by
      rw [← h]
      exact hg
    exact hW

/-- A section lies in the contraction of `𝒦` along `f` exactly when its image under `f` lies in
`𝒦`. -/
theorem mem_contraction_sections_iff {𝒦 : X.IdealSheafData} {f : X ⟶ Y} {U : Opens Y}
    {s : Y.presheaf.obj (op U)} :
    s ∈ (𝒦.contraction f).sections (op U) ↔
      f.hom.c.app (op U) s ∈ 𝒦.sections (op ((Opens.map f.hom.base).obj U)) := by
  rw [mem_sections (N := 𝒦.contraction f), mem_sections (N := 𝒦)]
  exact Iff.rfl

/-- Extension along `f` is left adjoint to contraction along `f`. -/
theorem extension_le_iff_le_contraction {𝒥 : Y.IdealSheafData} {f : X ⟶ Y}
    {𝒦 : X.IdealSheafData} : 𝒥.extension f ≤ 𝒦 ↔ 𝒥 ≤ 𝒦.contraction f := by
  rw [extension_le_iff, le_iff_sections (N₁ := 𝒥)]
  exact ⟨fun h U s hs ↦ mem_contraction_sections_iff.mpr (h U.unop s hs),
    fun h U s hs ↦ mem_contraction_sections_iff.mp (h (op U) hs)⟩

/-- Extension and contraction of ideal sheaves along a morphism form a Galois connection. -/
theorem gc_extension_contraction (f : X ⟶ Y) :
    GaloisConnection (extension · f) (contraction · f) :=
  fun _ _ ↦ extension_le_iff_le_contraction

/-- Extension along `f` is monotone. -/
@[gcongr]
theorem extension_mono {𝒥 𝒥' : Y.IdealSheafData} (h : 𝒥 ≤ 𝒥') (f : X ⟶ Y) :
    𝒥.extension f ≤ 𝒥'.extension f :=
  (gc_extension_contraction f).monotone_l h

/-- Contraction along `f` is monotone. -/
@[gcongr]
theorem contraction_mono {𝒦 𝒦' : X.IdealSheafData} (h : 𝒦 ≤ 𝒦') (f : X ⟶ Y) :
    𝒦.contraction f ≤ 𝒦'.contraction f :=
  (gc_extension_contraction f).monotone_u h

/-- The extension of the zero ideal sheaf is zero. -/
@[simp]
theorem extension_bot (f : X ⟶ Y) : (⊥ : Y.IdealSheafData).extension f = ⊥ :=
  (gc_extension_contraction f).l_bot

/-- The contraction of the unit ideal sheaf is the unit ideal sheaf. -/
@[simp]
theorem contraction_top (f : X ⟶ Y) : (⊤ : X.IdealSheafData).contraction f = ⊤ :=
  (gc_extension_contraction f).u_top

/-- The contraction of the zero ideal sheaf is the kernel. -/
@[simp]
theorem contraction_bot (f : X ⟶ Y) : (⊥ : X.IdealSheafData).contraction f = ker f :=
  ext_sections (R := Y.sheaf) fun U ↦ Ideal.ext fun s ↦ by
    rw [mem_contraction_sections_iff (U := U.unop), mem_ker_sections_iff,
      bot_sections (R := X.sheaf), Ideal.mem_bot]

/-- Contraction along the identity does not change an ideal sheaf. -/
@[simp]
theorem contraction_id (𝒦 : X.IdealSheafData) : 𝒦.contraction (𝟙 X) = 𝒦 :=
  -- the sheaf map of the identity is the identity on sections, by `PresheafedSpace.id_c`
  ext_sections (R := X.sheaf) fun _ ↦ Ideal.ext fun _ ↦ Iff.rfl

/-- Contraction along a composite is the composite of the contractions. -/
theorem contraction_comp (𝒦 : Z.IdealSheafData) (g : Z ⟶ X) (f : X ⟶ Y) :
    𝒦.contraction (g ≫ f) = (𝒦.contraction g).contraction f :=
  -- the sheaf map of `g ≫ f` is that of `f` followed by that of `g`, by `PresheafedSpace.comp_c`
  ext_sections (R := Y.sheaf) fun _ ↦ Ideal.ext fun _ ↦ Iff.rfl

/-- Extension along a composite is the composite of the extensions. -/
theorem extension_comp (𝒥 : Y.IdealSheafData) (g : Z ⟶ X) (f : X ⟶ Y) :
    𝒥.extension (g ≫ f) = (𝒥.extension f).extension g :=
  (((gc_extension_contraction f).compose (gc_extension_contraction g)).l_unique
    (gc_extension_contraction (g ≫ f)) fun 𝒦 ↦ (contraction_comp 𝒦 g f).symm).symm

/-! ### Kernels, extensions and contractions -/

/-- The kernel of a composite is the contraction of the kernel of its first factor. -/
theorem contraction_ker (g : Z ⟶ X) (f : X ⟶ Y) : (ker g).contraction f = ker (g ≫ f) := by
  rw [← contraction_bot, ← contraction_bot, contraction_comp]

/-- Precomposition can only enlarge the kernel. -/
theorem ker_le_ker_comp (g : Z ⟶ X) (f : X ⟶ Y) : ker f ≤ ker (g ≫ f) := by
  rw [← contraction_ker, ← contraction_bot]
  exact contraction_mono bot_le f

/-- An ideal sheaf lies in the kernel of `f` exactly when its extension along `f` is zero. -/
theorem le_ker_iff_extension_eq_bot {𝒥 : Y.IdealSheafData} {f : X ⟶ Y} :
    𝒥 ≤ ker f ↔ 𝒥.extension f = ⊥ := by
  rw [← contraction_bot, ← extension_le_iff_le_contraction, le_bot_iff]

/-- The extension of the kernel of `f` along `f` is zero. -/
@[simp]
theorem extension_ker (f : X ⟶ Y) : (ker f).extension f = ⊥ :=
  le_ker_iff_extension_eq_bot.mp le_rfl

/-! ### Ideals of definition -/

/-- An ideal sheaf `𝒥` on a formal scheme `X` is an ideal of definition if every point of `X` lies
in an open formal spectrum `Spf A ⊆ X` on which `𝒥` restricts to the ideal sheaf `J^Δ` of an
ideal of definition `J` of `A`, the kernel of the projection of `O_{Spf A}` onto the structure
sheaf of `Spec (A ⧸ J)`. -/
def IsIdealOfDefinition (𝒥 : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A) (_ : IsTopologicalRing A)
    (_ : IsAdicRing A) (f : ofSpf A ⟶ X), LocallyRingedSpace.IsOpenImmersion f.hom ∧
      x ∈ Set.range f.hom.base ∧ ∃ (J : Ideal A) (hJ : IsAdic J),
        𝒥.extension f = Spf.idealSheaf (IsAdicRing.ideal_spec A).2.1 hJ

/-- On a formal spectrum `Spf A`, the ideal sheaf `J^Δ` of an ideal of definition `J` of `A` is an
ideal of definition. -/
theorem isIdealOfDefinition_idealSheaf {A : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsAdicRing A] {J : Ideal A} (hJ : IsAdic J) :
    IsIdealOfDefinition (X := ofSpf A) (Spf.idealSheaf (IsAdicRing.ideal_spec A).2.1 hJ) :=
  fun x ↦ ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, 𝟙 _,
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (𝟙 (Spf A))), ⟨x, rfl⟩, J, hJ,
    extension_id _⟩

/-- The unit ideal sheaf is not an ideal of definition of a nonempty formal scheme: an ideal of
definition `J` of an adic ring with an open prime ideal is a proper ideal. -/
theorem not_isIdealOfDefinition_top [Nonempty X] :
    ¬ IsIdealOfDefinition (⊤ : X.IdealSheafData) := by
  intro h
  obtain ⟨A, _, _, _, _, f, -, ⟨y, -⟩, J, hJ, hfJ⟩ := h (Classical.arbitrary X)
  have := (IsAdicRing.ideal_spec A).2.2
  -- the global sections of `J^Δ` are `J`, and those of the unit ideal sheaf are everything
  have hJtop : J = ⊤ := by
    rw [← Spf.idealSheaf_global (IsAdicRing.ideal_spec A).2.1 hJ, ← hfJ, extension_top]
    rw [toSubmodule_top]
    exact Ideal.comap_top
  subst hJtop
  -- the prime `y` is an open neighbourhood of zero, so it contains a power of `⊤`
  obtain ⟨n, hn⟩ :=
    (isAdic_iff.mp hJ).2 _ ((Spf.mem_carrier.mp y.property).mem_nhds y.val.asIdeal.zero_mem)
  exact y.val.isPrime.ne_top (eq_top_iff.mpr fun a _ ↦ hn (by rw [Ideal.top_pow]; trivial))

end IdealSheafData

end TauCeti.FormalScheme

namespace AlgebraicGeometry.Scheme

open TauCeti TauCeti.FormalScheme TauCeti.FormalScheme.IdealSheafData

/-- The zero ideal sheaf is an ideal of definition of an ordinary scheme regarded as a formal
scheme: on an affine open `Spec R`, with `R` discrete, it is the ideal sheaf of the ideal of
definition `0` of `R`. -/
theorem isIdealOfDefinition_bot_toFormalScheme (Y : Scheme.{u}) :
    IsIdealOfDefinition (X := Y.toFormalScheme) ⊥ := by
  intro x
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  let : TopologicalSpace Γ(Y, U) := ⊥
  have : DiscreteTopology Γ(Y, U) := ⟨rfl⟩
  let e := (Spf.discreteIsoSpec Γ(Y, U)).symm
  -- `Y.toFormalScheme` has the locally ringed space of `Y`, so `hU.fromSpec` lands in it
  refine ⟨Γ(Y, U), inferInstance, inferInstance, inferInstance, inferInstance,
    InducedCategory.homMk (X := ofSpf Γ(Y, U)) (Y := Y.toFormalScheme)
      (e.inv ≫ hU.fromSpec.toLRSHom),
    @LocallyRingedSpace.IsOpenImmersion.comp _ _ _ e.inv inferInstance hU.fromSpec.toLRSHom
      hU.isOpenImmersion_fromSpec, ?_, ⊥, is_bot_adic_iff.mpr inferInstance, ?_⟩
  · exact ((LocallyRingedSpace.range_iso_inv_comp e _).trans hU.range_fromSpec).ge hx
  · rw [extension_bot, Spf.idealSheaf_bot]
    -- both sides are the zero ideal sheaf of the structure sheaf of `Spf Γ(Y, U)`
    rfl

end AlgebraicGeometry.Scheme
