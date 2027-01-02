/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Ideal.Stalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Stalk
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalBasis
import TauCeti.LinearAlgebra.TensorProduct.Cyclic
import TauCeti.Topology.Sheaves.Stalks.FiniteFamilies

/-!
# Local equations of ideal sheaves

Let `R` be a sheaf of commutative rings on a topological space and `N ⊆ R` an ideal sheaf. A
*local equation* of `N` over an open set `U`
(`SheafOfModules.Submodule.IsLocalEquation`) is a section `t` of `R` over `U` whose germs are
nonzerodivisors and generate the stalks of `N`.

A local equation is a basis of `N` over `U`: over every open `V ⊆ U` the sections of `N` are the
multiples of `t`, and the factor is unique (`IsLocalEquation.sections_eq_span`,
`IsLocalEquation.bijective_smul_map`). The factor exists near every point by the condition on
stalks, and these local factors glue because `t` is a nonzerodivisor. Conversely a section with this
property over every `V ⊆ U` is a local equation (`IsLocalEquation.of_forall_sections_eq_span`).
Therefore an ideal sheaf is invertible as a sheaf of modules exactly when it has a local equation
near every point (`isInvertible_toSheafOfModules_iff`).

The unit section is a local equation of the unit ideal sheaf, and products of local equations are
local equations of the product of the ideal sheaves. Along a morphism of ringed spaces, the
inclusion of an ideal sheaf with a local equation `t` stays injective on stalks exactly where the
image of `t` is a nonzerodivisor (`injective_stalkMapCommRing_pullback_map_ι_iff`).

## Main declarations

* `SheafOfModules.Submodule.IsLocalEquation`: local equations of an ideal sheaf.
* `SheafOfModules.Submodule.IsLocalEquation.sections_eq_span`: division by a local equation.
* `SheafOfModules.Submodule.isInvertible_toSheafOfModules_iff`: invertible ideal sheaves are those
  with local equations.
* `SheafOfModules.Submodule.injective_stalkMapCommRing_pullback_map_ι_iff`: when the inverse image
  of the inclusion of an ideal sheaf with a local equation is injective on stalks.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique IV*, 21.2.
* [Stacks Project, Tag 01WQ](https://stacks.math.columbia.edu/tag/01WQ).
-/

public section

universe u

open CategoryTheory Opposite TopologicalSpace TopCat.Presheaf
open TauCeti.SheafOfModules

namespace SheafOfModules.Submodule

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}

/-- A section `t` of `R` over `U` is a **local equation** of the ideal sheaf `N` over `U` if at
every point `x` of `U` the germ of `t` is a nonzerodivisor of `R_x` generating the stalk of `N`. -/
structure IsLocalEquation (N : (SheafOfModules.unit (ringCatSheaf R)).Submodule) {U : Opens X}
    (t : R.obj.obj (op U)) : Prop where
  /-- The germs of a local equation are nonzerodivisors. -/
  germ_mem_nonZeroDivisors (x : X) (hx : x ∈ U) :
    germ R.obj U x hx t ∈ nonZeroDivisors ↑(stalk R.obj x)
  /-- The germs of a local equation generate the stalks of the ideal sheaf. -/
  stalkIdeal_eq (x : X) (hx : x ∈ U) : N.stalkIdeal x = Ideal.span {germ R.obj U x hx t}

namespace IsLocalEquation

variable {N N₁ N₂ : (SheafOfModules.unit (ringCatSheaf R)).Submodule} {U V : Opens X}
  {t t₁ t₂ : R.obj.obj (op U)}

/-- Local equations restrict to smaller open sets. -/
lemma map (h : N.IsLocalEquation t) (i : V ⟶ U) : N.IsLocalEquation (R.obj.map i.op t) where
  germ_mem_nonZeroDivisors x hx := by
    rw [germ_res_apply]
    exact h.germ_mem_nonZeroDivisors x _
  stalkIdeal_eq x hx := by
    rw [germ_res_apply]
    exact h.stalkIdeal_eq x _

/-- A local equation of `N` is a section of `N`. -/
lemma mem_sections (h : N.IsLocalEquation t) : t ∈ N.sections (op U) :=
  mem_sections_iff_forall_germ_mem.mpr fun x hx ↦
    (h.stalkIdeal_eq x hx).ge (Ideal.mem_span_singleton_self _)

/-- A local equation is a nonzerodivisor of the ring of sections. -/
lemma mem_nonZeroDivisors (h : N.IsLocalEquation t) : t ∈ nonZeroDivisors (R.obj.obj (op U)) :=
  mem_nonZeroDivisors_iff_right.mpr fun r hr ↦ section_ext R U r 0 fun x hx ↦ by
    rw [map_zero]
    refine (mul_right_mem_nonZeroDivisors_eq_zero_iff (h.germ_mem_nonZeroDivisors x hx)).mp ?_
    rw [← map_mul, hr, map_zero]

/-- **Division by a local equation.** The sections of `N` over the domain of a local equation `t`
are the multiples of `t`: the quotients, which exist locally, are unique and glue. -/
theorem sections_eq_span (h : N.IsLocalEquation t) : N.sections (op U) = Ideal.span {t} := by
  refine le_antisymm (fun s hs ↦ Ideal.mem_span_singleton'.mpr ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr h.mem_sections)
  -- quotients of `s` by `t` exist near every point
  have hloc (x : U) : ∃ (V : Opens X) (i : V ⟶ U) (r : R.obj.obj (op V)), x.val ∈ V ∧
      r * R.obj.map i.op t = R.obj.map i.op s := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp <|
      (h.stalkIdeal_eq x x.property).le (germ_mem_stalkIdeal hs x.property)
    obtain ⟨V, hxV, i, j, r, -, hr⟩ := exists_germ_eq_and_mul_map_eq R.obj ha
    exact ⟨V, i, r, hxV, Subsingleton.elim j i ▸ hr⟩
  choose V i r hxV hr using hloc
  -- the quotients agree on overlaps, so they glue
  obtain ⟨q, hq, -⟩ := TopCat.Sheaf.existsUnique_gluing' R V U i
    (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV _⟩) r fun x y ↦ by
      have hres (z : U) (k : V x ⊓ V y ⟶ V z) :
          R.obj.map k.op (r z) * R.obj.map (k ≫ i z).op t = R.obj.map (k ≫ i z).op s := by
        have := congrArg (R.obj.map k.op) (hr z)
        rwa [map_mul, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp]
          at this
      exact mul_cancel_right_mem_nonZeroDivisors
        (h.map (Opens.infLELeft _ _ ≫ i x)).mem_nonZeroDivisors |>.mp <|
          (hres x _).trans (hres y (Opens.infLERight _ _)).symm
  refine ⟨q, section_ext R U _ _ fun x hx ↦ ?_⟩
  rw [← germ_res_apply R.obj (i ⟨x, hx⟩) x (hxV _), ← germ_res_apply R.obj (i ⟨x, hx⟩) x (hxV _) s,
    map_mul, hq, hr]

/-- **Local equations are local bases.** Over every open subset `V` of the domain of a local
equation `t`, every section of the sheaf of modules `N` is a unique multiple of the restriction
of `t`. -/
lemma bijective_smul_map (h : N.IsLocalEquation t) (i : V ⟶ U) :
    Function.Bijective fun r : R.obj.obj (op V) ↦
      r • N.toSheafOfModules.val.map i.op
        ⟨t, (SheafOfModules.Submodule.mem_sections (R := R)).mp h.mem_sections⟩ := by
  refine ⟨fun r r' hr ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · exact (mul_cancel_right_mem_nonZeroDivisors (h.map i).mem_nonZeroDivisors).mp <|
      (N.val_toSheafOfModules_smul_map i.op r _).symm.trans <|
        (congrArg Subtype.val hr).trans (N.val_toSheafOfModules_smul_map i.op r' _)
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp <|
      (h.map i).sections_eq_span.le ((SheafOfModules.Submodule.mem_sections (R := R)).mpr hs)
    exact ⟨r, Subtype.ext ((N.val_toSheafOfModules_smul_map i.op r _).trans hr)⟩

/-- A section whose restriction to every smaller open set is a nonzerodivisor generating the
sections of `N` is a local equation of `N`. -/
theorem of_forall_sections_eq_span
    (h : ∀ (V : Opens X) (i : V ⟶ U), R.obj.map i.op t ∈ nonZeroDivisors (R.obj.obj (op V)) ∧
      N.sections (op V) = Ideal.span {R.obj.map i.op t}) : N.IsLocalEquation t where
  germ_mem_nonZeroDivisors x hx := by
    refine mem_nonZeroDivisors_iff_right.mpr fun a ha ↦ ?_
    obtain ⟨V, hxV, i, j, r, rfl, hr⟩ := exists_germ_eq_and_mul_map_eq R.obj (hxU := hx) (s := 0)
      (ha.trans (map_zero _).symm)
    rw [map_zero] at hr
    rw [mem_nonZeroDivisors_iff_right.mp (h V j).1 r hr, map_zero]
  stalkIdeal_eq x hx := by
    refine le_antisymm (fun a ha ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · obtain ⟨V, hxV, s, hs, rfl⟩ := mem_stalkIdeal_iff.mp ha
      have hs' := N.map_sections_le (Opens.infLELeft V U).op (Ideal.mem_map_of_mem _ hs)
      rw [(h _ (Opens.infLERight V U)).2] at hs'
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hs'
      have hx' : x ∈ V ⊓ U := Opens.mem_inf.mpr ⟨hxV, hx⟩
      refine Ideal.mem_span_singleton'.mpr ⟨germ R.obj _ x hx' r, ?_⟩
      rw [← germ_res_apply R.obj (Opens.infLERight V U) x hx' t, ← map_mul, hr]
      exact germ_res_apply R.obj _ x hx' s
    · refine germ_mem_stalkIdeal ?_ hx
      have := (h U (𝟙 U)).2.ge (Ideal.mem_span_singleton_self _)
      rwa [op_id, R.obj.map_id] at this

/-- The unit section is a local equation of the unit ideal sheaf. -/
lemma one : (⊤ : (SheafOfModules.unit (ringCatSheaf R)).Submodule).IsLocalEquation
    (1 : R.obj.obj (op U)) where
  germ_mem_nonZeroDivisors x hx := by
    rw [map_one]
    exact one_mem _
  stalkIdeal_eq x hx := by rw [map_one, stalkIdeal_top, Ideal.span_singleton_one]

/-- The product of local equations of two ideal sheaves is a local equation of their product. -/
lemma mul (h₁ : N₁.IsLocalEquation t₁) (h₂ : N₂.IsLocalEquation t₂) :
    (N₁ * N₂).IsLocalEquation (t₁ * t₂) where
  germ_mem_nonZeroDivisors x hx := by
    rw [map_mul]
    exact mul_mem (h₁.germ_mem_nonZeroDivisors x hx) (h₂.germ_mem_nonZeroDivisors x hx)
  stalkIdeal_eq x hx := by
    rw [stalkIdeal_mul, h₁.stalkIdeal_eq x hx, h₂.stalkIdeal_eq x hx,
      Ideal.span_singleton_mul_span_singleton, map_mul]

/-- The powers of a local equation of an ideal sheaf are local equations of its powers. -/
lemma pow (h : N.IsLocalEquation t) (n : ℕ) : (N ^ n).IsLocalEquation (t ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, one_eq_top (R := R)]
    exact one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

end IsLocalEquation

/-- **Invertible ideal sheaves.** An ideal sheaf is invertible as a sheaf of modules exactly when it
has a local equation near every point. -/
theorem isInvertible_toSheafOfModules_iff
    {N : (SheafOfModules.unit (ringCatSheaf R)).Submodule} :
    IsInvertible N.toSheafOfModules ↔
      ∀ x : X, ∃ (U : Opens X) (t : R.obj.obj (op U)), x ∈ U ∧ N.IsLocalEquation t := by
  refine ⟨fun _ x ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨ι, W, hW, s, hs⟩ := IsInvertible.exists_bijective_smul N.toSheafOfModules
    obtain ⟨U, -, ⟨i, ⟨f⟩⟩, hxU⟩ := hW ⊤ x trivial
    refine ⟨W i, (s i).val, f.le hxU, .of_forall_sections_eq_span fun V j ↦ ⟨?_, ?_⟩⟩
    · refine mem_nonZeroDivisors_iff_right.mpr fun r hr ↦ (hs i V j).1 (Subtype.ext ?_)
      exact (N.val_toSheafOfModules_smul_map j.op r (s i)).trans <| hr.trans <|
        (zero_mul _).symm.trans (N.val_toSheafOfModules_smul_map j.op 0 (s i)).symm
    · ext a
      rw [Ideal.mem_span_singleton']
      refine ⟨fun ha ↦ ?_, ?_⟩
      · obtain ⟨r, hr⟩ := (hs i V j).2 ⟨a, (mem_sections (R := R)).mp ha⟩
        exact ⟨r, (N.val_toSheafOfModules_smul_map j.op r (s i)).symm.trans
          (congrArg Subtype.val hr)⟩
      · rintro ⟨r, rfl⟩
        exact Ideal.mul_mem_left _ r <| N.map_sections_le j.op <|
          Ideal.mem_map_of_mem _ ((mem_sections (R := R)).mpr (s i).property)
  · choose U t hxU ht using h
    refine .of_bijective_smul (M := N.toSheafOfModules) U
      ((Opens.coversTop_iff (X : Type u) U).mpr
        (.mk (top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxU x⟩)))
      (fun x ↦ ⟨t x, (mem_sections (R := R)).mp (ht x).mem_sections⟩)
      fun x V i ↦ (ht x).bijective_smul_map i

/-! ### Inverse images -/

section Pullback

variable {X Y : TopCat.{u}} {𝒪X : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {𝒪Y : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}} {f : Y ⟶ X}
  (φ : ringCatSheaf 𝒪X ⟶
    ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf 𝒪Y))

/-- **Inverse images of ideal sheaves with a local equation.** If the stalk of `N` at `f y` is
generated by a nonzerodivisor `t`, then the stalk at `y` of `φ^* N ⟶ φ^* 𝒪_X` is injective exactly
when the image of `t` in `𝒪_{Y,y}` is a nonzerodivisor. -/
theorem injective_stalkMapCommRing_pullback_map_ι_iff
    (N : (SheafOfModules.unit (ringCatSheaf 𝒪X)).Submodule) (y : Y)
    {t : ↑(stalk 𝒪X.obj (f y))} (ht : t ∈ nonZeroDivisors ↑(stalk 𝒪X.obj (f y)))
    (h : N.stalkIdeal (f y) = Ideal.span {t}) :
    Function.Injective (PresheafOfModules.stalkMapCommRing (S := 𝒪Y.obj) y
        ((pullback φ).map N.ι).val) ↔
      ringStalkMap φ y t ∈ nonZeroDivisors ↑(stalk 𝒪Y.obj y) := by
  let := stalkAlgebra φ y
  let e := (PresheafOfModules.unitStalkLinearEquivCommRing (f y) 𝒪X.obj).symm
  refine (injective_stalkMapCommRing_pullback_map_iff φ _ y N.ι).trans <|
    (EquivLike.comp_injective _ (e.baseChange _ ↑(stalk 𝒪Y.obj y) _ _)).symm.trans ?_
  have key := LinearMap.injective_baseChange_iff_of_range_eq_span_singleton
    (S := ↑(stalk 𝒪Y.obj y)) (stalkToRing_injective N (f y)) ht ((range_stalkToRing N _).trans h)
  have hcomp := (congrArg (LinearMap.baseChange ↑(stalk 𝒪Y.obj y)) (stalkToRing_def N (f y))).trans
    (LinearMap.baseChange_comp _ _)
  rw [hcomp] at key
  -- by definition of `stalkAlgebra`, the structure map of the algebra `𝒪_{Y,y}` is the stalk map
  exact key

end Pullback

end SheafOfModules.Submodule
