/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import Mathlib.AlgebraicGeometry.FunctionField
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Hom
import TauCeti.AlgebraicGeometry.LineBundle.Hom.Basic
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Line-bundle rigidity along two sections

Suppose each point of the base has an open neighborhood whose inverse image admits a
section of the line bundle with nonvanishing locus the whole inverse image. Suppose
also that over each affine open of the base, the pullbacks of every unit on its
inverse image along the two sections differ by the image of a base-ring unit.
Normalizing local frames at the generic point gives isomorphic pullbacks.
-/

public section

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X Y : Scheme.{u}}

open TauCeti.AlgebraicGeometry (preimage_preimage_of_comp_eq_id)

section

variable {R : Type u} [CommRing R] [X.Over (Spec (.of R))]
  {π : Y ⟶ X} {s t : X ⟶ Y} (hs : s ≫ π = 𝟙 X) (ht : t ≫ π = 𝟙 X)
  (M : Y.Modules)

private theorem restrict_pullbackSectionsLE_eq_smul_of_restrict_eq
    {U U₀ W : X.Opens} (hi : W ≤ U) (h₀ : W ≤ U₀)
    {a : Γ(M, π ⁻¹ᵁ U)} {a₀ : Γ(M, π ⁻¹ᵁ U₀)} (u : Γ(Y, π ⁻¹ᵁ W))
    (hu : u • M.presheaf.map (homOfLE (π.preimage_mono h₀)).op a₀ =
      M.presheaf.map (homOfLE (π.preimage_mono hi)).op a) :
    ((pullback s).obj M).presheaf.map (homOfLE hi).op
        (s.pullbackSectionsLE M _ U (preimage_preimage_of_comp_eq_id π hs _).ge a) =
      s.appLE _ W (preimage_preimage_of_comp_eq_id π hs _).ge u •
        s.pullbackSectionsLE M _ W (h₀.trans (preimage_preimage_of_comp_eq_id π hs _).ge) a₀ := by
  let hW := (preimage_preimage_of_comp_eq_id π hs W).ge
  have restrict {V : X.Opens} (hV : W ≤ V) (v : Γ(M, π ⁻¹ᵁ V)) :=
    s.pullbackSectionsLE_map M _ W (hV.trans (preimage_preimage_of_comp_eq_id π hs _).ge)
      (homOfLE (π.preimage_mono hV)) hW v
  rw [Scheme.Hom.presheaf_map_pullbackSectionsLE, ← restrict hi a, ← hu]
  simp only [LinearMap.map_smulₛₗ, restrict h₀ a₀]

variable [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y M]

private theorem exists_frameIso_reference {U U₀ W : X.Opens} (hi : W ≤ U) (h₀ : W ≤ U₀)
    {a : Γ(M, π ⁻¹ᵁ U)} {a₀ : Γ(M, π ⁻¹ᵁ U₀)}
    (ha : M.nonvanishingLocus a = π ⁻¹ᵁ U) (ha₀ : M.nonvanishingLocus a₀ = π ⁻¹ᵁ U₀)
    (hratio : ∀ u : Γ(Y, π ⁻¹ᵁ W)ˣ, ∃ c : Rˣ,
      s.appLE _ W (preimage_preimage_of_comp_eq_id π hs _).ge u =
        (X.baseRingToStructurePresheaf R).app (op W) (c : R) *
          t.appLE _ W (preimage_preimage_of_comp_eq_id π ht _).ge u) :
    ∃ e : ((pullback s).obj M).over U ≅ ((pullback t).obj M).over U,
      (e.hom.val.app (op (Over.mk (homOfLE hi)))).hom
        (s.pullbackSectionsLE M _ W (h₀.trans (preimage_preimage_of_comp_eq_id π hs _).ge) a₀) =
          t.pullbackSectionsLE M _ W (h₀.trans (preimage_preimage_of_comp_eq_id π ht _).ge) a₀ := by
  let j := homOfLE (π.preimage_mono hi)
  let j₀ := homOfLE (π.preimage_mono h₀)
  obtain ⟨u, hu⟩ := exists_units_smul_eq_of_nonvanishingLocus_eq (nonvanishingLocus_map_eq j ha)
    (nonvanishingLocus_map_eq j₀ ha₀)
  obtain ⟨c, hc⟩ := hratio u
  let L := (pullback s).obj M
  let N := (pullback t).obj M
  let p := s.pullbackSectionsLE M _ U (preimage_preimage_of_comp_eq_id π hs _).ge a
  let q := t.pullbackSectionsLE M _ U (preimage_preimage_of_comp_eq_id π ht _).ge a
  let b := Units.map ((X.baseRingToStructurePresheaf R).app (op U)).hom.toMonoidHom c
  have hp : L.nonvanishingLocus p = U :=
    Scheme.Hom.nonvanishingLocus_pullbackSectionsLE_eq_of_comp_eq_id hs ha le_rfl
  have hq : N.nonvanishingLocus q = U :=
    Scheme.Hom.nonvanishingLocus_pullbackSectionsLE_eq_of_comp_eq_id ht ha le_rfl
  let hb := (nonvanishingLocus_units_smul b q).trans hq
  let e := frameIso hp hb
  let ps := s.pullbackSectionsLE M _ W (h₀.trans (preimage_preimage_of_comp_eq_id π hs _).ge) a₀
  let pt := t.pullbackSectionsLE M _ W (h₀.trans (preimage_preimage_of_comp_eq_id π ht _).ge) a₀
  let k₁ := s.appLE _ W (preimage_preimage_of_comp_eq_id π hs _).ge (u : Γ(Y, π ⁻¹ᵁ W))
  let k₂ := t.appLE _ W (preimage_preimage_of_comp_eq_id π ht _).ge (u : Γ(Y, π ⁻¹ᵁ W))
  have hpW : L.presheaf.map (homOfLE hi).op p = k₁ • ps :=
    restrict_pullbackSectionsLE_eq_smul_of_restrict_eq hs M hi h₀ u hu
  have hqW : N.presheaf.map (homOfLE hi).op q = k₂ • pt :=
    restrict_pullbackSectionsLE_eq_smul_of_restrict_eq ht M hi h₀ u hu
  let φ : Γ(L, W) →ₗ[Γ(X, W)] Γ(N, W) :=
    (e.hom.val.app (op (Over.mk (homOfLE hi)))).hom
  have hk₁ : IsUnit k₁ :=
    u.isUnit.map (s.appLE _ W (preimage_preimage_of_comp_eq_id π hs _).ge).hom
  have hφ : φ ps = pt := by
    apply hk₁.smul_left_cancel.mp
    calc
      k₁ • φ ps = φ (L.presheaf.map (homOfLE hi).op p) := by
        rw [hpW, LinearMap.map_smul]
      _ = N.presheaf.map (homOfLE hi).op ((b : Γ(X, U)) • q) :=
        frameIso_hom_apply_map hp hb (homOfLE hi)
      _ = k₁ • pt := by
        rw [Modules.map_smul, hqW, smul_smul]
        let _ : Algebra R Γ(X, U) := X.algebraOfOver R U
        let _ : Algebra R Γ(X, W) := X.algebraOfOver R W
        have hbW : X.presheaf.map (homOfLE hi).op ↑b =
            (X.baseRingToStructurePresheaf R).app (op W) (c : R) :=
          Scheme.presheaf_map_algebraMap (homOfLE hi) (c : R)
        rw [hbW, ← hc]
  exact ⟨e, hφ⟩

end

private theorem hom_app_pullback_reference_restrict
    {π : Y ⟶ X} {s t : X ⟶ Y} (hs : s ≫ π = 𝟙 X) (ht : t ≫ π = 𝟙 X)
    (M : Y.Modules) {U U₀ W V : X.Opens} (i : W ≤ U) (j : W ≤ U₀)
    (r : V ≤ W) (a₀ : Γ(M, π ⁻¹ᵁ U₀))
    (φ : ((pullback s).obj M).over U ⟶ ((pullback t).obj M).over U)
    (hφ : (φ.val.app (op (Over.mk (homOfLE i)))).hom
        (s.pullbackSectionsLE M _ W (j.trans (preimage_preimage_of_comp_eq_id π hs _).ge) a₀) =
      t.pullbackSectionsLE M _ W (j.trans (preimage_preimage_of_comp_eq_id π ht _).ge) a₀) :
    (φ.val.app (op (Over.mk (homOfLE (r.trans i))))).hom
        (s.pullbackSectionsLE M _ V
          ((r.trans j).trans (preimage_preimage_of_comp_eq_id π hs _).ge) a₀) =
      t.pullbackSectionsLE M _ V
        ((r.trans j).trans (preimage_preimage_of_comp_eq_id π ht _).ge) a₀ := by
  have hnat := over_hom_app_map φ (homOfLE i) (homOfLE r)
    (s.pullbackSectionsLE M _ W (j.trans (preimage_preimage_of_comp_eq_id π hs _).ge) a₀)
  have h := hnat.trans (congrArg (((pullback t).obj M).presheaf.map (homOfLE r).op) hφ)
  have hi : homOfLE r ≫ homOfLE i = homOfLE (r.trans i) := Subsingleton.elim _ _
  rw [hi] at h
  simp only [Scheme.Hom.presheaf_map_pullbackSectionsLE] at h
  exact h

private theorem hom_app_eq_of_pullback_reference [IsIntegral X]
    {π : Y ⟶ X} {s t : X ⟶ Y} (hs : s ≫ π = 𝟙 X) (ht : t ≫ π = 𝟙 X)
    (M : Y.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y M]
    {U₀ U₁ U₂ W₁ W₂ V : X.Opens} (hW₁ : W₁ ≤ U₁ ⊓ U₀) (hW₂ : W₂ ≤ U₂ ⊓ U₀)
    (hi : V ≤ U₁) (hj : V ≤ U₂) (hZ : Nonempty (V ⊓ (W₁ ⊓ W₂) : X.Opens))
    (e : Γ(M, π ⁻¹ᵁ U₀)) (he : M.nonvanishingLocus e = π ⁻¹ᵁ U₀)
    {φ₁ : ((pullback s).obj M).over U₁ ⟶ ((pullback t).obj M).over U₁}
    {φ₂ : ((pullback s).obj M).over U₂ ⟶ ((pullback t).obj M).over U₂}
    (hφ₁ : (φ₁.val.app (op (Over.mk (homOfLE (hW₁.trans inf_le_left))))).hom
        (s.pullbackSectionsLE M _ W₁
          ((hW₁.trans inf_le_right).trans (preimage_preimage_of_comp_eq_id π hs _).ge) e) =
      t.pullbackSectionsLE M _ W₁
        ((hW₁.trans inf_le_right).trans (preimage_preimage_of_comp_eq_id π ht _).ge) e)
    (hφ₂ : (φ₂.val.app (op (Over.mk (homOfLE (hW₂.trans inf_le_left))))).hom
        (s.pullbackSectionsLE M _ W₂
          ((hW₂.trans inf_le_right).trans (preimage_preimage_of_comp_eq_id π hs _).ge) e) =
      t.pullbackSectionsLE M _ W₂
        ((hW₂.trans inf_le_right).trans (preimage_preimage_of_comp_eq_id π ht _).ge) e)
    (m : Γ((pullback s).obj M, V)) :
    (φ₁.val.app (op (Over.mk (homOfLE hi)))).hom m =
      (φ₂.val.app (op (Over.mk (homOfLE hj)))).hom m := by
  let Z := V ⊓ (W₁ ⊓ W₂)
  have : Nonempty Z := hZ
  have hZ₁ : Z ≤ W₁ := inf_le_right.trans inf_le_left
  have hZ₂ : Z ≤ W₂ := inf_le_right.trans inf_le_right
  have hZ₀ : Z ≤ U₀ := hZ₁.trans (hW₁.trans inf_le_right)
  let p := s.pullbackSectionsLE M _ Z
    (hZ₀.trans (preimage_preimage_of_comp_eq_id π hs _).ge) e
  have hp : ((pullback s).obj M).nonvanishingLocus p = Z :=
    Scheme.Hom.nonvanishingLocus_pullbackSectionsLE_eq_of_comp_eq_id hs he hZ₀
  let k : Z ⟶ V := homOfLE inf_le_left
  have hk₁ : k ≫ homOfLE hi = homOfLE (hZ₁.trans (hW₁.trans inf_le_left)) :=
    Subsingleton.elim _ _
  have hk₂ : k ≫ homOfLE hj = homOfLE (hZ₂.trans (hW₂.trans inf_le_left)) :=
    Subsingleton.elim _ _
  apply hom_app_eq_of_frame_on_subopen _ _ (homOfLE hi) (homOfLE hj) k hp _ m
  rw [hk₁, hk₂]
  have h₁ := hom_app_pullback_reference_restrict hs ht M
    (hW₁.trans inf_le_left) (hW₁.trans inf_le_right) hZ₁ e _ hφ₁
  have h₂ := hom_app_pullback_reference_restrict hs ht M
    (hW₂.trans inf_le_left) (hW₂.trans inf_le_right) hZ₂ e _ hφ₂
  exact h₁.trans h₂.symm

/-- Let `X` be integral over a ring `R` and let `s` and `t` be sections of `π : Y ⟶ X`.
Assume every point of `X` has an open neighborhood `U` whose inverse image admits a
section of the line bundle with nonvanishing locus all of `π ⁻¹ᵁ U`. For each affine open
`W` and every unit in `Γ(Y, π ⁻¹ᵁ W)`, assume its pullbacks along `s` and `t` differ by
the image of a unit of `R`. Then the two line-bundle pullbacks are isomorphic. -/
theorem nonempty_iso_pullback_of_unitRatios [IsIntegral X]
    {R : Type u} [CommRing R] [X.Over (Spec (.of R))]
    (π : Y ⟶ X) {s t : X ⟶ Y} (hs : s ≫ π = 𝟙 X) (ht : t ≫ π = 𝟙 X)
    (M : Y.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y M]
    (hgen : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ e : Γ(M, π ⁻¹ᵁ U),
      M.nonvanishingLocus e = π ⁻¹ᵁ U)
    (hratio : ∀ W : X.Opens, IsAffineOpen W → ∀ u : Γ(Y, π ⁻¹ᵁ W)ˣ, ∃ c : Rˣ,
      s.appLE (π ⁻¹ᵁ W) W (preimage_preimage_of_comp_eq_id π hs _).ge u =
        (X.baseRingToStructurePresheaf R).app (op W) (c : R) *
          t.appLE (π ⁻¹ᵁ W) W (preimage_preimage_of_comp_eq_id π ht _).ge u) :
    Nonempty ((pullback s).obj M ≅ (pullback t).obj M) := by
  -- Normalize each local isomorphism against the frame near the generic point, then glue.
  choose U hx e he using hgen
  let x₀ := genericPoint X
  have hx₀ (V : X.Opens) (hV : Nonempty V) : x₀ ∈ V := by
    obtain ⟨x⟩ := hV
    exact ((genericPoint_spec X).specializes (Set.mem_univ x.val)).mem_open V.isOpen x.property
  have hW (i : X) : ∃ W : X.Opens, IsAffineOpen W ∧ x₀ ∈ W ∧ W ≤ U i ⊓ U x₀ := by
    have : Nonempty (U i) := ⟨⟨i, hx i⟩⟩
    exact exists_isAffineOpen_mem_and_subset ⟨hx₀ (U i) inferInstance, hx x₀⟩
  choose W hWa hWx hWle using hW
  let L := (pullback s).obj M
  let N := (pullback t).obj M
  have hloc (i : X) : ∃ iso : L.over (U i) ≅ N.over (U i),
      (iso.hom.val.app (op (Over.mk (homOfLE ((hWle i).trans inf_le_left))))).hom
          (s.pullbackSectionsLE M _ (W i)
            (((hWle i).trans inf_le_right).trans
              (preimage_preimage_of_comp_eq_id π hs _).ge) (e x₀)) =
        t.pullbackSectionsLE M _ (W i)
          (((hWle i).trans inf_le_right).trans
            (preimage_preimage_of_comp_eq_id π ht _).ge) (e x₀) :=
    exists_frameIso_reference hs ht M ((hWle i).trans inf_le_left)
      ((hWle i).trans inf_le_right) (he i) (he x₀) (hratio (W i) (hWa i))
  choose iso hIso using hloc
  have hcover : (⊤ : X.Opens) ≤ iSup U := fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hx x⟩
  refine ⟨SheafOfModules.isoOfOpenCover L N U (le_antisymm le_top hcover) iso
    (fun i j V hi hj m ↦ ?_)⟩
  by_cases hV : Nonempty V
  · exact hom_app_eq_of_pullback_reference hs ht M (hWle i) (hWle j) hi hj
      ⟨⟨x₀, hx₀ V hV, hWx i, hWx j⟩⟩ (e x₀) (he x₀) (hIso i) (hIso j) m
  · have : IsEmpty V := not_nonempty_iff.mp hV
    exact section_ext_of_isEmpty (U := V) _ _

end AlgebraicGeometry.Scheme.Modules
