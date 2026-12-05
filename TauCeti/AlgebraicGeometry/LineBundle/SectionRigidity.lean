/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import Mathlib.AlgebraicGeometry.FunctionField
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalBasis
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Hom
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.LineBundle.Germ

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

open Scheme.Hom (le_preimage_preimage_of_comp_eq_id)

private theorem exists_units_smul_eq_of_frames {U : X.Opens} {M : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] {s t : Γ(M, U)}
    (hs : M.nonvanishingLocus s = U) (ht : M.nonvanishingLocus t = U) :
    ∃ a : Γ(X, U)ˣ, (a : Γ(X, U)) • t = s := by
  obtain ⟨a, ha⟩ := surjective_smul_of_le_nonvanishingLocus (M := M) ht.ge s
  obtain ⟨b, hb⟩ := surjective_smul_of_le_nonvanishingLocus (M := M) hs.ge t
  beta_reduce at ha hb
  have hab : a * b = 1 := by
    apply injective_smul_of_le_nonvanishingLocus (M := M) hs.ge
    beta_reduce
    rw [mul_smul, hb, ha, one_smul]
  have h : IsUnit a := IsUnit.of_mul_eq_one b hab
  exact ⟨h.unit, by simpa only [IsUnit.unit_spec] using ha⟩

private theorem nonvanishingLocus_map_eq {M : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    {U W : X.Opens} (j : W ⟶ U) {s : Γ(M, U)} (hs : M.nonvanishingLocus s = U) :
    M.nonvanishingLocus (M.presheaf.map j.op s) = W := by
  rw [nonvanishingLocus_map, hs, inf_eq_left.mpr j.le]

private theorem nonvanishingLocus_units_smul {M : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    {U : X.Opens} (a : Γ(X, U)ˣ) (s : Γ(M, U)) :
    M.nonvanishingLocus ((a : Γ(X, U)) • s) = M.nonvanishingLocus s := by
  rw [nonvanishingLocus_smul, X.basicOpen_of_isUnit a.isUnit,
    inf_eq_right.mpr (nonvanishingLocus_le s)]

private theorem bijective_smul_of_frame {M : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    {U : X.Opens} {a : Γ(M, U)} (ha : M.nonvanishingLocus a = U) :
    ∀ W : X.Opens, ∀ j : W ⟶ U,
      Function.Bijective fun r : Γ(X, W) ↦ r • M.presheaf.map j.op a := by
  simpa only [Category.comp_id] using (le_nonvanishingLocus_iff a (𝟙 U)).mp ha.ge

private noncomputable def localHomApp {L N : X.Modules} {U W : X.Opens}
    (φ : L.over U ⟶ N.over U) (j : W ⟶ U) : Γ(L, W) →ₗ[Γ(X, W)] Γ(N, W) :=
  (φ.val.app (op (Over.mk j))).hom

private noncomputable def frameIso {M N : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    {U : X.Opens} {a : Γ(M, U)} {b : Γ(N, U)}
    (ha : M.nonvanishingLocus a = U) (hb : N.nonvanishingLocus b = U) :
    M.over U ≅ N.over U :=
  (TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul a (bijective_smul_of_frame ha)).symm ≪≫
    TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul b (bijective_smul_of_frame hb)

private theorem frameIso_hom_apply {M N : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    {U W : X.Opens} {a : Γ(M, U)} {b : Γ(N, U)}
    (ha : M.nonvanishingLocus a = U) (hb : N.nonvanishingLocus b = U)
    (j : W ⟶ U) (r : Γ(X, W)) :
    localHomApp (frameIso ha hb).hom j (r • M.presheaf.map j.op a) =
      r • N.presheaf.map j.op b := by
  let e := TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul a (bijective_smul_of_frame ha)
  let f := TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul b (bijective_smul_of_frame hb)
  let J := op (Over.mk j)
  have he : e.hom.val.app J r = r • M.presheaf.map j.op a :=
    TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul_hom_val_app a
      (bijective_smul_of_frame ha) (Over.mk j) r
  have hf : f.hom.val.app J r = r • N.presheaf.map j.op b :=
    TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul_hom_val_app b
      (bijective_smul_of_frame hb) (Over.mk j) r
  -- Evaluating the composite identifies it with the inverse source frame followed by the target.
  -- Evaluate the composite of the frame isomorphisms in the category of modules on the open.
  change f.hom.val.app J (e.inv.val.app J (r • M.presheaf.map j.op a)) = _
  rw [← he]
  let O := SheafOfModules.unit (X.ringCatSheaf.over U)
  have h := congrArg (fun p : O ⟶ O ↦ p.val.app J r) e.hom_inv_id
  exact (congrArg (f.hom.val.app J) h).trans hf

section

variable {R : Type u} [CommRing R] [X.Over (Spec (.of R))]
  {π : Y ⟶ X} {s t : X ⟶ Y} (hs : s ≫ π = 𝟙 X) (ht : t ≫ π = 𝟙 X)
  (M : Y.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y M]

private theorem scalar_restrict {U W : X.Opens} (i : W ⟶ U) (r : R) :
    X.presheaf.map i.op ((X.baseRingToStructurePresheaf R).app (op U) r) =
      (X.baseRingToStructurePresheaf R).app (op W) r :=
  (ConcreteCategory.congr_hom ((X.baseRingToStructurePresheaf R).naturality i.op) r).symm

private theorem exists_frameIso_reference {U U₀ W : X.Opens} (hi : W ≤ U) (h₀ : W ≤ U₀)
    {a : Γ(M, π ⁻¹ᵁ U)} {a₀ : Γ(M, π ⁻¹ᵁ U₀)}
    (ha : M.nonvanishingLocus a = π ⁻¹ᵁ U) (ha₀ : M.nonvanishingLocus a₀ = π ⁻¹ᵁ U₀)
    (hratio : ∀ u : Γ(Y, π ⁻¹ᵁ W)ˣ, ∃ c : Rˣ,
      s.appLE _ W (le_preimage_preimage_of_comp_eq_id hs le_rfl) u =
        (X.baseRingToStructurePresheaf R).app (op W) (c : R) *
          t.appLE _ W (le_preimage_preimage_of_comp_eq_id ht le_rfl) u) :
    ∃ e : ((pullback s).obj M).over U ≅ ((pullback t).obj M).over U,
      localHomApp e.hom (homOfLE hi)
        (s.pullbackSectionsLE M _ W (le_preimage_preimage_of_comp_eq_id hs h₀) a₀) =
          t.pullbackSectionsLE M _ W (le_preimage_preimage_of_comp_eq_id ht h₀) a₀ := by
  let j := homOfLE (π.preimage_mono hi)
  let j₀ := homOfLE (π.preimage_mono h₀)
  obtain ⟨u, hu⟩ := exists_units_smul_eq_of_frames (nonvanishingLocus_map_eq j ha)
    (nonvanishingLocus_map_eq j₀ ha₀)
  obtain ⟨c, hc⟩ := hratio u
  let L := (pullback s).obj M
  let N := (pullback t).obj M
  let p := s.pullbackSectionsLE M _ U (le_preimage_preimage_of_comp_eq_id hs le_rfl) a
  let q := t.pullbackSectionsLE M _ U (le_preimage_preimage_of_comp_eq_id ht le_rfl) a
  let b := Units.map ((X.baseRingToStructurePresheaf R).app (op U)).hom.toMonoidHom c
  have hp : L.nonvanishingLocus p = U := by
    simp only [L, p, Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, ha,
      ← Scheme.Hom.comp_preimage, hs, Scheme.Hom.id_preimage, inf_idem]
  have hq : N.nonvanishingLocus q = U := by
    simp only [N, q, Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, ha,
      ← Scheme.Hom.comp_preimage, ht, Scheme.Hom.id_preimage, inf_idem]
  let hb := (nonvanishingLocus_units_smul b q).trans hq
  let e := frameIso hp hb
  let ps := s.pullbackSectionsLE M _ W (le_preimage_preimage_of_comp_eq_id hs h₀) a₀
  let pt := t.pullbackSectionsLE M _ W (le_preimage_preimage_of_comp_eq_id ht h₀) a₀
  let k₁ := s.appLE _ W (le_preimage_preimage_of_comp_eq_id hs le_rfl) (u : Γ(Y, π ⁻¹ᵁ W))
  let k₂ := t.appLE _ W (le_preimage_preimage_of_comp_eq_id ht le_rfl) (u : Γ(Y, π ⁻¹ᵁ W))
  have hpW : L.presheaf.map (homOfLE hi).op p = k₁ • ps := by
    simp only [L, p, ps, k₁, Scheme.Hom.presheaf_map_pullbackSectionsLE]
    rw [← s.pullbackSectionsLE_map M _ W _ j (le_preimage_preimage_of_comp_eq_id hs le_rfl), ← hu,
      LinearMap.map_smulₛₗ, s.pullbackSectionsLE_map M _ W _ j₀]
  have hqW : N.presheaf.map (homOfLE hi).op q = k₂ • pt := by
    simp only [N, q, pt, k₂, Scheme.Hom.presheaf_map_pullbackSectionsLE]
    rw [← t.pullbackSectionsLE_map M _ W _ j (le_preimage_preimage_of_comp_eq_id ht le_rfl), ← hu,
      LinearMap.map_smulₛₗ, t.pullbackSectionsLE_map M _ W _ j₀]
  let φ := localHomApp e.hom (homOfLE hi)
  have hk₁ : IsUnit k₁ :=
    u.isUnit.map (s.appLE _ W (le_preimage_preimage_of_comp_eq_id hs le_rfl)).hom
  refine ⟨e, ?_⟩
  -- Use the section modules over W to cancel the action of the unit.
  -- Read the restricted frame morphism as a linear map on sections.
  change φ ps = pt
  apply hk₁.smul_left_cancel.mp
  calc
    k₁ • φ ps = φ (L.presheaf.map (homOfLE hi).op p) := by
      rw [hpW, LinearMap.map_smul]
    _ = N.presheaf.map (homOfLE hi).op ((b : Γ(X, U)) • q) := by
      simpa only [one_smul] using frameIso_hom_apply hp hb (homOfLE hi) 1
    _ = k₁ • pt := by
      rw [Modules.map_smul, hqW, smul_smul]
      have hbW : X.presheaf.map (homOfLE hi).op ↑b =
          (X.baseRingToStructurePresheaf R).app (op W) (c : R) :=
        scalar_restrict (homOfLE hi) (c : R)
      rw [hbW, ← hc]

end

private theorem localHomApp_naturality {L N : X.Modules} {U W V : X.Opens}
    (φ : L.over U ⟶ N.over U) (j : W ⟶ U) (i : V ⟶ W) (z : Γ(L, W)) :
    localHomApp φ (i ≫ j) (L.presheaf.map i.op z) =
      N.presheaf.map i.op (localHomApp φ j z) :=
  PresheafOfModules.naturality_apply φ.val
    (Over.homMk i : Over.mk (i ≫ j) ⟶ Over.mk j).op z

private theorem localHomApp_eq_of_frame_on_subopen [IsIntegral X]
    {L N : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    {U U' W Z : X.Opens} [Nonempty Z]
    (φ : L.over U ⟶ N.over U) (ψ : L.over U' ⟶ N.over U')
    (i : W ⟶ U) (j : W ⟶ U') (k : Z ⟶ W) {a : Γ(L, Z)}
    (ha : L.nonvanishingLocus a = Z)
    (hab : localHomApp φ (k ≫ i) a = localHomApp ψ (k ≫ j) a)
    (m : Γ(L, W)) : localHomApp φ i m = localHomApp ψ j m := by
  let N' : TauCeti.AlgebraicGeometry.InvertibleSheaf X := ⟨N, inferInstance⟩
  apply N'.map_injective_of_isIntegral k
  rw [← localHomApp_naturality, ← localHomApp_naturality]
  obtain ⟨r, hr⟩ := surjective_smul_of_le_nonvanishingLocus ha.ge (L.presheaf.map k.op m)
  beta_reduce at hr
  rw [← hr, LinearMap.map_smul, LinearMap.map_smul, hab]

private theorem localHomApp_pullback_reference_restrict
    {π : Y ⟶ X} {s t : X ⟶ Y} (hs : s ≫ π = 𝟙 X) (ht : t ≫ π = 𝟙 X)
    (M : Y.Modules) {U U₀ W V : X.Opens} (i : W ≤ U) (j : W ≤ U₀)
    (r : V ≤ W) (a₀ : Γ(M, π ⁻¹ᵁ U₀))
    (φ : ((pullback s).obj M).over U ⟶ ((pullback t).obj M).over U)
    (hφ : localHomApp φ (homOfLE i)
        (s.pullbackSectionsLE M _ W (le_preimage_preimage_of_comp_eq_id hs j) a₀) =
      t.pullbackSectionsLE M _ W (le_preimage_preimage_of_comp_eq_id ht j) a₀) :
    localHomApp φ (homOfLE (r.trans i))
        (s.pullbackSectionsLE M _ V (le_preimage_preimage_of_comp_eq_id hs (r.trans j)) a₀) =
      t.pullbackSectionsLE M _ V (le_preimage_preimage_of_comp_eq_id ht (r.trans j)) a₀ := by
  have h := localHomApp_naturality φ (homOfLE i) (homOfLE r)
    (s.pullbackSectionsLE M _ W (le_preimage_preimage_of_comp_eq_id hs j) a₀)
  have hi : homOfLE r ≫ homOfLE i = homOfLE (r.trans i) := Subsingleton.elim _ _
  rw [hφ, hi] at h
  simpa only [Scheme.Hom.presheaf_map_pullbackSectionsLE] using h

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
      s.appLE (π ⁻¹ᵁ W) W (le_preimage_preimage_of_comp_eq_id hs le_rfl) u =
        (X.baseRingToStructurePresheaf R).app (op W) (c : R) *
          t.appLE (π ⁻¹ᵁ W) W (le_preimage_preimage_of_comp_eq_id ht le_rfl) u) :
    Nonempty ((pullback s).obj M ≅ (pullback t).obj M) := by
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
      localHomApp iso.hom (homOfLE ((hWle i).trans inf_le_left))
          (s.pullbackSectionsLE M _ (W i)
            (le_preimage_preimage_of_comp_eq_id hs ((hWle i).trans inf_le_right)) (e x₀)) =
        t.pullbackSectionsLE M _ (W i)
          (le_preimage_preimage_of_comp_eq_id ht ((hWle i).trans inf_le_right)) (e x₀) :=
    exists_frameIso_reference hs ht M ((hWle i).trans inf_le_left)
      ((hWle i).trans inf_le_right) (he i) (he x₀) (hratio (W i) (hWa i))
  choose iso hIso using hloc
  have hcover : (⊤ : X.Opens) ≤ iSup U := fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hx x⟩
  refine SheafOfModules.nonempty_iso_of_openCover L N U (le_antisymm le_top hcover) iso
    fun i j V hi hj m ↦ ?_
  let a := homOfLE hi
  let b := homOfLE hj
  -- Evaluate the restricted isomorphisms on the section module over the overlap.
  change localHomApp (iso i).hom a m = localHomApp (iso j).hom b m
  by_cases hV : Nonempty V
  · let Z := V ⊓ (W i ⊓ W j)
    have : Nonempty Z := ⟨⟨x₀, hx₀ V hV, hWx i, hWx j⟩⟩
    have hZi : Z ≤ W i := inf_le_right.trans inf_le_left
    have hZj : Z ≤ W j := inf_le_right.trans inf_le_right
    have hZ₀ : Z ≤ U x₀ := hZi.trans ((hWle i).trans inf_le_right)
    let p := s.pullbackSectionsLE M _ Z (le_preimage_preimage_of_comp_eq_id hs hZ₀) (e x₀)
    have hp : L.nonvanishingLocus p = Z := by
      simp only [L, p, Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, he,
        ← Scheme.Hom.comp_preimage, hs, Scheme.Hom.id_preimage, inf_eq_left.mpr hZ₀]
    let k : Z ⟶ V := homOfLE inf_le_left
    have hi : k ≫ a = homOfLE (hZi.trans ((hWle i).trans inf_le_left)) :=
      Subsingleton.elim _ _
    have hj : k ≫ b = homOfLE (hZj.trans ((hWle j).trans inf_le_left)) :=
      Subsingleton.elim _ _
    apply localHomApp_eq_of_frame_on_subopen _ _ a b k hp _ m
    rw [hi, hj]
    have h₁ := localHomApp_pullback_reference_restrict hs ht M
      ((hWle i).trans inf_le_left) ((hWle i).trans inf_le_right) hZi (e x₀) _ (hIso i)
    have h₂ := localHomApp_pullback_reference_restrict hs ht M
      ((hWle j).trans inf_le_left) ((hWle j).trans inf_le_right) hZj (e x₀) _ (hIso j)
    exact h₁.trans h₂.symm
  · have : IsEmpty V := not_nonempty_iff.mp hV
    exact section_ext_of_isEmpty _ _

end AlgebraicGeometry.Scheme.Modules
