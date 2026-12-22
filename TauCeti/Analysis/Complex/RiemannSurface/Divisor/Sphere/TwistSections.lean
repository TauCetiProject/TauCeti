/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.LineBundle.Sections
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Cohomology

/-!
# Divisor-sheaf sections of the native sphere twist

The two frames of the native line `𝒪(k)` on the Riemann sphere agree with those of
the projectivization twist under `OnePoint.equivProjectivization`, which is analytic in
both directions.
Transporting the actual sections in those frames identifies the native holomorphic
sections with the divisor-sheaf sections of `k[∞]` via the existing sheaf isomorphism.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Springer, 1981, §§16–17.
-/

public noncomputable section

open Bundle CategoryTheory Filter OnePoint Opposite Set TopologicalSpace
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology

namespace TauCeti.RiemannSurface

open _root_.TauCeti.AlgebraicGeometry (WeilDivisor)

local notation "𝕊" => OnePoint ℂ
local notation "ℙ¹" => ℙ ℂ (Fin 2 → ℂ)

private abbrev projCore (k : ℤ) := Projectivization.twistCore (𝕜 := ℂ) (n := 1) k

private def sphereFrame (x : 𝕊) : Fin 2 :=
  open Classical in if x = (∞ : 𝕊) then 0 else 1

private theorem mem_affineOpen_sphereFrame (x : 𝕊) :
    equivProjectivization ℂ x ∈ Projectivization.affineOpen (sphereFrame x) := by
  by_cases hx : x = (∞ : 𝕊) <;> simp [sphereFrame, hx]

private theorem sphereFrame_transition_one (k : ℤ) {x : 𝕊} (hx : x ≠ (∞ : 𝕊)) :
    Projectivization.twistTransition k (sphereFrame x) 1 (equivProjectivization ℂ x) = 1 := by
  rw [sphereFrame, ite_eq_right hx]
  exact Projectivization.twistTransition_self k
    ((equivProjectivization_mem_affineOpen_one_iff x).2 hx)

private theorem sphereFrame_transition_zero (k : ℤ) {x : 𝕊}
    (hx : x ≠ ((0 : ℂ) : 𝕊)) :
    Projectivization.twistTransition k (sphereFrame x) 0 (equivProjectivization ℂ x) =
      OnePoint.twistTransition k x (∞ : 𝕊) x := by
  induction x using OnePoint.rec with
  | infty =>
    rw [sphereFrame, ite_eq_left rfl, OnePoint.twistTransition_self]
    exact Projectivization.twistTransition_self k
      ((equivProjectivization_mem_affineOpen_zero_iff (∞ : 𝕊)).2 hx)
  | coe z =>
    rw [sphereFrame, ite_eq_right (coe_ne_infty z),
      Projectivization.twistTransition_one_zero_equivProjectivization
      k (z : 𝕊) (coe_ne_infty z), OnePoint.twistTransition_coe_infty, invChart_coe, affineChart_coe,
      inv_zpow', zpow_neg]

private def readOnProjectivization (k : ℤ) (s : 𝕊 → ℂ) (y : ℙ¹) : ℂ :=
  Projectivization.twistTransition k (sphereFrame ((equivProjectivization ℂ).symm y))
    ((projCore k).indexAt y) y * s ((equivProjectivization ℂ).symm y)

private def readOnSphere (k : ℤ) (t : ℙ¹ → ℂ) (x : 𝕊) : ℂ :=
  Projectivization.twistTransition k ((projCore k).indexAt (equivProjectivization ℂ x))
    (sphereFrame x) (equivProjectivization ℂ x) * t (equivProjectivization ℂ x)

private theorem projectiveCoord_readOnProjectivization (k : ℤ) (s : 𝕊 → ℂ)
    (j : Fin 2) (x : 𝕊) :
    Projectivization.twistTransition k ((projCore k).indexAt (equivProjectivization ℂ x)) j
        (equivProjectivization ℂ x) * readOnProjectivization k s (equivProjectivization ℂ x) =
      Projectivization.twistTransition k (sphereFrame x) j (equivProjectivization ℂ x) * s x := by
  rw [readOnProjectivization, Equiv.symm_apply_apply, ← mul_assoc,
    Projectivization.twistTransition_mul_twistTransition k _ _
      (Projectivization.mem_affineOpen_twistCore_indexAt k _)]

private theorem nativeCoord_readOnSphere (k : ℤ) (t : ℙ¹ → ℂ) (j : Fin 2) (x : 𝕊) :
    Projectivization.twistTransition k (sphereFrame x) j (equivProjectivization ℂ x) *
        readOnSphere k t x =
      Projectivization.twistTransition k ((projCore k).indexAt (equivProjectivization ℂ x)) j
        (equivProjectivization ℂ x) * t (equivProjectivization ℂ x) := by
  rw [readOnSphere, ← mul_assoc,
    Projectivization.twistTransition_mul_twistTransition k _ _ (mem_affineOpen_sphereFrame x)]

private theorem readOnSphere_readOnProjectivization (k : ℤ) (s : 𝕊 → ℂ) (x : 𝕊) :
    readOnSphere k (readOnProjectivization k s) x = s x := by
  rw [readOnSphere, projectiveCoord_readOnProjectivization,
    Projectivization.twistTransition_self k (mem_affineOpen_sphereFrame x), one_mul]

private theorem readOnProjectivization_readOnSphere (k : ℤ) (t : ℙ¹ → ℂ) (y : ℙ¹) :
    readOnProjectivization k (readOnSphere k t) y = t y := by
  obtain ⟨x, rfl⟩ := (equivProjectivization ℂ).surjective y
  rw [readOnProjectivization, Equiv.symm_apply_apply, nativeCoord_readOnSphere,
    Projectivization.twistTransition_self k (Projectivization.mem_affineOpen_twistCore_indexAt k _),
    one_mul]

private theorem contMDiff_readOnProjectivization {k : ℤ} (s : holomorphicTwistSections k) :
    ContMDiff 𝓘(ℂ, Fin 1 → ℂ) (𝓘(ℂ, Fin 1 → ℂ).prod 𝓘(ℂ)) ω
      (fun y : ℙ¹ ↦ TotalSpace.mk' ℂ (E := (projCore k).Fiber) y
        (readOnProjectivization k s.val y)) := by
  have hs := contMDiffOn_coeffs_of_mem_holomorphicTwistSections s.property
  rw [Projectivization.contMDiff_section_twistCore_iff]
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · refine (hs.2.comp contMDiff_equivProjectivization_symm.contMDiffOn ?_).congr ?_
    · intro y hy
      simpa only [mem_preimage, mem_compl_singleton_iff,
        ← equivProjectivization_mem_affineOpen_zero_iff,
        Equiv.apply_symm_apply] using hy
    · intro y hy
      obtain ⟨x, rfl⟩ := (equivProjectivization ℂ).surjective y
      have hx := (equivProjectivization_mem_affineOpen_zero_iff x).1 hy
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rw [projectiveCoord_readOnProjectivization, sphereFrame_transition_zero k hx]
  · refine (hs.1.comp contMDiff_equivProjectivization_symm.contMDiffOn ?_).congr ?_
    · intro y hy
      simpa only [mem_preimage, mem_compl_singleton_iff,
        ← equivProjectivization_mem_affineOpen_one_iff,
        Equiv.apply_symm_apply] using hy
    · intro y hy
      obtain ⟨x, rfl⟩ := (equivProjectivization ℂ).surjective y
      have hx := (equivProjectivization_mem_affineOpen_one_iff x).1 hy
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rw [projectiveCoord_readOnProjectivization, sphereFrame_transition_one k hx, one_mul]

private theorem contMDiff_readOnSphere {k : ℤ} {t : ℙ¹ → ℂ}
    (ht : ContMDiff 𝓘(ℂ, Fin 1 → ℂ) (𝓘(ℂ, Fin 1 → ℂ).prod 𝓘(ℂ)) ω
      (fun y : ℙ¹ ↦ TotalSpace.mk' ℂ (E := (projCore k).Fiber) y (t y))) :
    ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun x : 𝕊 ↦ TotalSpace.mk' ℂ (E := (OnePoint.twistCore k).Fiber) x
        (readOnSphere k t x)) := by
  have hc := (Projectivization.contMDiff_section_twistCore_iff k t).1 ht
  rw [OnePoint.contMDiff_section_twistCore_iff]
  constructor
  · refine ((hc 1).comp contMDiff_equivProjectivization.contMDiffOn fun x hx ↦
        (equivProjectivization_mem_affineOpen_one_iff x).2 hx).congr fun x hx ↦ ?_
    simp only [Function.comp_apply, ← nativeCoord_readOnSphere, sphereFrame_transition_one k hx,
      one_mul]
  · refine ((hc 0).comp contMDiff_equivProjectivization.contMDiffOn fun x hx ↦
        (equivProjectivization_mem_affineOpen_zero_iff x).2 hx).congr fun x hx ↦ ?_
    simp only [Function.comp_apply, ← nativeCoord_readOnSphere, sphereFrame_transition_zero k hx]

private abbrev projectiveOpen : Opens ℙ¹ :=
  (Opens.map Projectivization.projectiveLineToSphere).obj ⊤

private abbrev projectiveSections (k : ℤ) :=
  (holomorphicSectionSheaf 𝓘(ℂ, Fin 1 → ℂ) ℂ (projCore k).Fiber).obj.obj (op projectiveOpen)

private theorem mem_projectiveOpen (y : ℙ¹) : y ∈ projectiveOpen :=
  Projectivization.mem_map_projectiveLineToSphere.2 (Opens.mem_top _)

private theorem contMDiff_projectiveSection {k : ℤ} (s : projectiveSections k) :
    ContMDiff 𝓘(ℂ, Fin 1 → ℂ) (𝓘(ℂ, Fin 1 → ℂ).prod 𝓘(ℂ)) ω
      (fun y : ℙ¹ ↦ TotalSpace.mk' ℂ (E := (projCore k).Fiber) y
        (s ⟨y, mem_projectiveOpen y⟩)) := by
  intro y
  exact (contMDiffAt_subtype_iff (U := projectiveOpen) (x := ⟨y, mem_projectiveOpen y⟩)
    (f := fun z ↦ TotalSpace.mk' ℂ (E := (projCore k).Fiber) z (s ⟨z, mem_projectiveOpen z⟩))).1
      (holomorphicSectionSheaf.contMDiff s ⟨y, mem_projectiveOpen y⟩)

/-- The projectivization section obtained by reading the native section in the preferred
projectivization frame at each point. -/
private def projectiveSectionOfSphere {k : ℤ} (s : holomorphicTwistSections k) :
    projectiveSections k :=
  holomorphicSectionSheaf.ofContMDiff
    (fun x : projectiveOpen ↦ (readOnProjectivization k s.val x : (projCore k).Fiber x))
    ((contMDiff_readOnProjectivization s).comp contMDiff_subtypeVal)

private theorem projectiveSectionOfSphere_apply {k : ℤ} (s : holomorphicTwistSections k)
    (x : projectiveOpen) :
    (projectiveSectionOfSphere s x : ℂ) = readOnProjectivization k s.val x := by
  unfold projectiveSectionOfSphere
  exact holomorphicSectionSheaf.ofContMDiff_apply _ _ x

/-- The native section obtained by reading a projectivization section in the sphere frame at
each point. -/
private def sphereSectionOfProjective {k : ℤ} (t : projectiveSections k) :
    holomorphicTwistSections k :=
  ⟨readOnSphere k (fun y ↦ (t ⟨y, mem_projectiveOpen y⟩ : ℂ)),
    mem_holomorphicTwistSections.2
      ((contMDiff_readOnSphere (contMDiff_projectiveSection t)).mdifferentiable (by simp))⟩

private theorem sphereSectionOfProjective_val {k : ℤ} (t : projectiveSections k) :
    (sphereSectionOfProjective t).val =
      readOnSphere k (fun y ↦ (t ⟨y, mem_projectiveOpen y⟩ : ℂ)) :=
  rfl

/-- The global section spaces of the native sphere line and its projectivization model,
identified using their affine and inverted frames. -/
private def sphereSectionsEquivProjective (k : ℤ) :
    holomorphicTwistSections k ≃ₗ[ℂ] projectiveSections k where
  toFun := projectiveSectionOfSphere
  invFun := sphereSectionOfProjective
  left_inv s := by
    ext x
    simp only [sphereSectionOfProjective_val, projectiveSectionOfSphere_apply,
      readOnSphere_readOnProjectivization]
  right_inv t := by
    apply holomorphicSectionSheaf.ext
    intro y
    rw [projectiveSectionOfSphere_apply, sphereSectionOfProjective_val]
    exact readOnProjectivization_readOnSphere k (fun z ↦ (t ⟨z, mem_projectiveOpen z⟩ : ℂ)) y
  map_add' s t := by
    apply holomorphicSectionSheaf.ext
    intro y
    rw [holomorphicSectionSheaf.add_apply]
    -- Read the sum in the scalar model to use the pointwise scalar distributive law.
    let value (u : projectiveSections k) : ℂ := u y
    change value (projectiveSectionOfSphere (s + t)) =
      value (projectiveSectionOfSphere s) + value (projectiveSectionOfSphere t)
    simp only [value, projectiveSectionOfSphere_apply,
      readOnProjectivization, Submodule.coe_add, Pi.add_apply, mul_add]
  map_smul' c s := by
    apply holomorphicSectionSheaf.ext
    intro y
    rw [RingHom.id_apply, holomorphicSectionSheaf.smul_apply]
    -- Scalar multiplication in the preferred line fibre is multiplication in the model `ℂ`.
    let value (u : projectiveSections k) : ℂ := u y
    change value (projectiveSectionOfSphere (c • s)) = c * value (projectiveSectionOfSphere s)
    simp only [value, projectiveSectionOfSphere_apply,
      readOnProjectivization, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]

private theorem sphereSectionsEquivProjective_symm_apply {k : ℤ} (t : projectiveSections k) :
    (sphereSectionsEquivProjective k).symm t = sphereSectionOfProjective t :=
  rfl

private def divisorSectionsEquivProjective (k : ℤ) :
    divisorSections (k • WeilDivisor.ofPoint (∞ : 𝕊)) ⊤ ≃ₗ[ℂ] projectiveSections k :=
  (divisorSheafSectionsEquiv _ ⊤).symm.trans
    (asIso ((Projectivization.twistCoreDivisorHom k).app (op ⊤))).toLinearEquiv

private theorem divisorSectionsEquivProjective_apply {k : ℤ}
    (f : divisorSections (k • WeilDivisor.ofPoint (∞ : 𝕊)) ⊤) :
    divisorSectionsEquivProjective k f = (Projectivization.twistCoreDivisorHom k).app (op ⊤)
      ((divisorSheafSectionsEquiv _ ⊤).symm f) := by
  simp only [divisorSectionsEquivProjective, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    asIso_hom]

/-- The actual global sections of the holomorphic twist are the normalized global sections
of the divisor sheaf of `k[∞]`. -/
def holomorphicTwistSectionsEquivDivisorSections (k : ℤ) :
    holomorphicTwistSections k ≃ₗ[ℂ] divisorSections (k • WeilDivisor.ofPoint (∞ : 𝕊)) ⊤ :=
  (sphereSectionsEquivProjective k).trans (divisorSectionsEquivProjective k).symm

/-- The inverse keeps the affine reading on the finite points. -/
@[simp]
theorem holomorphicTwistSectionsEquivDivisorSections_symm_apply_coe {k : ℤ}
    (f : divisorSections (k • WeilDivisor.ofPoint (∞ : 𝕊)) ⊤) (z : ℂ) :
    ((holomorphicTwistSectionsEquivDivisorSections k).symm f).val (z : 𝕊) =
      f.val ⟨(z : 𝕊), Opens.mem_top _⟩ := by
  rw [holomorphicTwistSectionsEquivDivisorSections, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, sphereSectionsEquivProjective_symm_apply, sphereSectionOfProjective_val]
  unfold readOnSphere
  beta_reduce
  rw [sphereFrame, ite_eq_right (coe_ne_infty z)]
  set x := equivProjectivization ℂ (z : 𝕊) with hxz
  have hx : x ∈ Projectivization.affineOpen 1 :=
    (equivProjectivization_mem_affineOpen_one_iff _).2 (coe_ne_infty z)
  have h : @Eq ℂ (divisorSectionsEquivProjective k f ⟨x, mem_projectiveOpen x⟩)
      (Projectivization.twistTransition k 1 ((projCore k).indexAt x) x *
        f.val ⟨(equivProjectivization ℂ).symm x, Opens.mem_top _⟩) := by
    have hformula := Projectivization.twistCoreDivisorHom_app_apply_of_mem_affineOpen_one
      ((divisorSheafSectionsEquiv _ ⊤).symm f) (mem_projectiveOpen x) hx
    -- The landed formula is an equality in the preferred fibre, which has scalar type `ℂ`.
    simpa only [divisorSectionsEquivProjective_apply, LinearEquiv.apply_symm_apply] using
      congrArg (fun w : (projCore k).Fiber x ↦ (show ℂ from w)) hformula
  rw [h, ← mul_assoc, Projectivization.twistTransition_mul_twistTransition k _ _
    (Projectivization.mem_affineOpen_twistCore_indexAt k x),
    Projectivization.twistTransition_self k hx, one_mul]
  simp only [hxz, Equiv.symm_apply_apply]

/-- The identification reads a section in its affine frame at every finite point. -/
@[simp]
theorem holomorphicTwistSectionsEquivDivisorSections_apply_coe {k : ℤ}
    (s : holomorphicTwistSections k) (z : ℂ) :
    (holomorphicTwistSectionsEquivDivisorSections k s).val ⟨(z : 𝕊), Opens.mem_top _⟩ =
      s.val (z : 𝕊) := by
  rw [← holomorphicTwistSectionsEquivDivisorSections_symm_apply_coe,
    LinearEquiv.symm_apply_apply]

/-- The divisor-sheaf value at infinity is normalized to zero when the divisor permits a pole. -/
theorem holomorphicTwistSectionsEquivDivisorSections_apply_infty_of_pos {k : ℤ} (hk : 0 < k)
    (s : holomorphicTwistSections k) :
    (holomorphicTwistSectionsEquivDivisorSections k s).val ⟨∞, Opens.mem_top _⟩ = 0 := by
  apply apply_eq_zero_of_mem_divisorSections
    (holomorphicTwistSectionsEquivDivisorSections k s).property
  rw [← WeilDivisor.single_eq_zsmul_ofPoint, Finsupp.single_eq_same]
  exact hk

private theorem holomorphicTwistSectionsEquivDivisorSections_apply_infty_zero
    (s : holomorphicTwistSections 0) :
    (holomorphicTwistSectionsEquivDivisorSections 0 s).val ⟨∞, Opens.mem_top _⟩ = s.val ∞ := by
  let f := holomorphicTwistSectionsEquivDivisorSections 0 s
  have hf := ((divisorSections.isDivisorSectionAt f (∞ : 𝕊)).contMDiffAt (by simp)).continuousAt
  have hs := contMDiffOn_coeffs_of_mem_holomorphicTwistSections s.property
  have hs' : ContinuousAt s.val (∞ : 𝕊) := by
    have hinfty : (∞ : 𝕊) ∈ ({((0 : ℂ) : 𝕊)}ᶜ : Set 𝕊) := infty_ne_coe 0
    simpa only [twistTransition_zero, one_mul] using
      (hs.2.contMDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hinfty)).continuousAt
  have heq : (fun x : 𝕊 ↦ f.val ⟨x, Opens.mem_top _⟩) =ᶠ[𝓝[≠] (∞ : 𝕊)] s.val := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 hx
    exact holomorphicTwistSectionsEquivDivisorSections_apply_coe s z
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hs'.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm)

/-- At infinity the divisor section has the prescribed value zero for positive twists
and the native value for nonpositive twists. -/
theorem holomorphicTwistSectionsEquivDivisorSections_apply_infty {k : ℤ}
    (s : holomorphicTwistSections k) :
    (holomorphicTwistSectionsEquivDivisorSections k s).val ⟨∞, Opens.mem_top _⟩ =
      if 0 < k then 0 else s.val ∞ := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hs : s = 0 := Subtype.ext ((Submodule.mem_bot ℂ).1
      ((holomorphicTwistSections_eq_bot hk).le s.property))
    simp [hs, not_lt_of_ge hk.le]
  · simpa using holomorphicTwistSectionsEquivDivisorSections_apply_infty_zero s
  · simp [hk, holomorphicTwistSectionsEquivDivisorSections_apply_infty_of_pos hk s]

/-- Away from inverted coordinate zero, the inverse reads the affine divisor section
multiplied by the native transition `w^k`. -/
theorem twistInvCoeff_holomorphicTwistSectionsEquivDivisorSections_symm_of_ne_zero {k : ℤ}
    (f : divisorSections (k • WeilDivisor.ofPoint (∞ : 𝕊)) ⊤) {w : ℂ} (hw : w ≠ 0) :
    twistInvCoeff k ((holomorphicTwistSectionsEquivDivisorSections k).symm f).val w =
      w ^ k * f.val ⟨(w⁻¹ : ℂ), Opens.mem_top _⟩ := by
  rw [twistInvCoeff_of_ne_zero _ _ hw,
    holomorphicTwistSectionsEquivDivisorSections_symm_apply_coe]

end TauCeti.RiemannSurface
