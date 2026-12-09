/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality
public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions

/-!
# Sections of line bundles on integral schemes

A section of a line bundle on an integral scheme is determined by its restriction to any
nonempty open subset, and even by its germ at any point of its domain. In particular, the
map to the generic stalk is injective, and a nonzero section has nonzero coefficients in every
local frame (`germ_ne_zero_of_smul_eq_map`). A rational section is regular on an open subset
exactly when it comes from the stalk at every point of that subset
(`mem_range_genericPoint_germ_iff`). These are the uniqueness and gluing inputs for realizing a
line bundle as a subsheaf of rational sections in the divisor--line-bundle correspondence.

The statements require only integrality; no Noetherian, dimension, or properness
hypotheses are needed.

See Hartshorne, *Algebraic Geometry*, II.6, for the rational-section construction of the
divisor associated with a line bundle. The local regularity argument extends the gluing argument
of `TauCeti.AlgebraicGeometry.Scheme.exists_germToFunctionField_eq_of_forall_mem_range`
from regular functions to line-bundle sections.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X]

private theorem map_injective_on_chart (L : InvertibleSheaf X) {T U V : X.Opens}
    (e : L.obj.over T ≅ SheafOfModules.unit (X.ringCatSheaf.over T))
    (i : V ⟶ U) (hU : U ≤ T) [Nonempty V] :
    Function.Injective (L.obj.presheaf.map i.op) := by
  let e' : (L.obj.over T).val.presheaf ≅
      (SheafOfModules.unit (X.ringCatSheaf.over T)).val.presheaf :=
    (SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).mapIso e
  let A : Over T := Over.mk (homOfLE hU)
  let B : Over T := Over.mk (homOfLE (i.le.trans hU))
  let f : B ⟶ A := Over.homMk i
  -- On the slice site, the restricted module and the unit evaluate as the original
  -- module and structure sheaf at the domain of the `Over` object.
  have hnat (s : Γ(L.obj, U)) :
      e'.hom.app (op B) (L.obj.presheaf.map i.op s) =
        X.presheaf.map i.op (e'.hom.app (op A) s) :=
    e'.hom.naturality_apply f.op s
  intro a b hab
  apply (ConcreteCategory.bijective_of_isIso (e'.hom.app (op A))).injective
  apply AlgebraicGeometry.map_injective_of_isIntegral X i
  rw [← hnat, ← hnat, hab]

/-- Restricting sections of a line bundle on an integral scheme to a nonempty open subset
is injective. -/
theorem map_injective_of_isIntegral (L : InvertibleSheaf X) {U V : X.Opens} (i : V ⟶ U)
    [Nonempty V] : Function.Injective (L.obj.presheaf.map i.op) := by
  classical
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
  let W : t.I → X.Opens := fun j ↦ U ⊓ t.X j
  intro a b hab
  apply TopCat.Sheaf.eq_of_locally_eq'
    (⟨L.obj.presheaf, L.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    W U (fun _ ↦ homOfLE inf_le_left)
  · intro x hx
    have hcover := (Opens.coversTop_iff (X : Type u) t.X).mp t.coversTop
    rw [IsOpenCover] at hcover
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hcover.symm ▸ Opens.mem_top x)
    exact Opens.mem_iSup.mpr ⟨j, hx, hj⟩
  · intro j
    by_cases hW : Nonempty (W j)
    · let := hW
      let Z : X.Opens := V ⊓ W j
      have : Nonempty Z := ⟨⟨genericPoint X,
        Scheme.genericPoint_mem V, Scheme.genericPoint_mem (W j)⟩⟩
      apply map_injective_on_chart L
        ((t.iso j).symm ≪≫
          TauCeti.SheafOfModules.freePUnitIsoUnit (X.ringCatSheaf.over (t.X j)))
        (homOfLE (inf_le_right : Z ≤ W j)) inf_le_right
      have h := congrArg (L.obj.presheaf.map (homOfLE (inf_le_left : Z ≤ V)).op) hab
      simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp] at h ⊢
      exact h
    · apply TopCat.Presheaf.section_ext
        (⟨L.obj.presheaf, L.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
      intro x hx
      exact (hW ⟨⟨x, hx⟩⟩).elim

/-- A section of a line bundle on an integral scheme is determined by its germ at any
point of its domain. At the generic point this embeds sections into rational sections. -/
theorem germ_injective_of_isIntegral (L : InvertibleSheaf X) {U : X.Opens} (x : X)
    (hx : x ∈ U) :
    Function.Injective (L.obj.presheaf.germ U x hx) := by
  intro a b hab
  obtain ⟨V, hxV, i, j, h⟩ := L.obj.presheaf.germ_eq x hx hx a b hab
  let : Nonempty V := ⟨⟨x, hxV⟩⟩
  exact L.map_injective_of_isIntegral i (by simpa only [Subsingleton.elim j i] using h)

/-- On an integral scheme, if a nonzero section `s` of a line bundle restricts on `V` to the
multiple `a • t` of a section `t`, then the germ of the regular function `a` at every point of
`V` is nonzero. -/
theorem germ_ne_zero_of_smul_eq_map (L : InvertibleSheaf X) {U V : X.Opens} (i : V ⟶ U)
    {s : Γ(L.obj, U)} (hs : s ≠ 0) {t : Γ(L.obj, V)} {a : Γ(X, V)}
    (ha : a • t = L.obj.presheaf.map i.op s) {x : X} (hx : x ∈ V) :
    X.presheaf.germ V x hx a ≠ 0 := by
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  intro h
  have ha0 : a = 0 :=
    _root_.AlgebraicGeometry.germ_injective_of_isIntegral X x hx (h.trans (map_zero _).symm)
  exact hs (L.map_injective_of_isIntegral i (by rw [← ha, ha0, zero_smul, map_zero]))

/-- A rational section of a line bundle is regular on a nonempty open subset if and only if
it lies in the image of the stalk at every point of that open subset. The local images are taken
under specialization to the generic stalk. -/
theorem mem_range_genericPoint_germ_iff (L : InvertibleSheaf X) {U : X.Opens}
    [Nonempty U] (q : L.obj.presheaf.stalk (genericPoint X)) :
    q ∈ Set.range (L.obj.presheaf.germ U (genericPoint X) (Scheme.genericPoint_mem U)) ↔
      ∀ x ∈ U, q ∈ Set.range
        (L.obj.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (Set.mem_univ x))) := by
  constructor
  · rintro ⟨s, rfl⟩ x hx
    refine ⟨L.obj.presheaf.germ U x hx s, ?_⟩
    exact ConcreteCategory.congr_hom (L.obj.presheaf.germ_stalkSpecializes hx _) s
  · intro hq
    -- Represent each local preimage by a section on a neighbourhood inside `U`.
    have hlocal : ∀ x : U, ∃ V : X.Opens, ∃ hx : (x : X) ∈ V, ∃ _ : V ≤ U,
        ∃ s : Γ(L.obj, V),
          L.obj.presheaf.germ V (genericPoint X)
            (((genericPoint_spec X).specializes (Set.mem_univ (x : X))).mem_open V.isOpen hx) s =
              q := by
      intro x
      obtain ⟨t, ht⟩ := hq x x.property
      obtain ⟨V, hVU, hx, s, rfl⟩ := L.obj.presheaf.exists_le_germ_eq t x.property
      refine ⟨V, hx, hVU, s, ?_⟩
      exact (ConcreteCategory.congr_hom (L.obj.presheaf.germ_stalkSpecializes hx _) s).symm.trans ht
    choose V hx hVU s hs using hlocal
    have hne : ∀ x : U, Nonempty (V x) := fun x ↦ ⟨⟨x, hx x⟩⟩
    -- All local sections have the same generic germ, so they agree on overlaps.
    have hcompat : TopCat.Presheaf.IsCompatible L.obj.presheaf V s := by
      intro x y
      have : Nonempty (V x ⊓ V y : X.Opens) :=
        ⟨⟨genericPoint X, @Scheme.genericPoint_mem X _ (V x) (hne x),
          @Scheme.genericPoint_mem X _ (V y) (hne y)⟩⟩
      apply L.germ_injective_of_isIntegral (genericPoint X) (Scheme.genericPoint_mem _)
      rw [L.obj.presheaf.germ_res_apply, L.obj.presheaf.germ_res_apply]
      exact (hs x).trans (hs y).symm
    obtain ⟨a, ha, -⟩ :=
      TopCat.Sheaf.existsUnique_gluing'
        (⟨L.obj.presheaf, L.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
        V U (fun x ↦ homOfLE (hVU x))
        (fun x hxU ↦ Opens.mem_iSup.mpr ⟨⟨x, hxU⟩, hx ⟨x, hxU⟩⟩) s hcompat
    obtain ⟨x⟩ := ‹Nonempty U›
    refine ⟨a, ?_⟩
    have hres : L.obj.presheaf.map (homOfLE (hVU x)).op a = s x := ha x
    rw [← hs x, ← hres, L.obj.presheaf.germ_res_apply]

end TauCeti.AlgebraicGeometry.InvertibleSheaf
