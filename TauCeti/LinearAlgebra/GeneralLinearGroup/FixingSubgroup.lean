/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.Prod.Shear
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.GeneralLinearGroup.SubmoduleOrbit

/-!
# Block-triangular parametrization of pointwise fixing subgroups

Given a submodule `H ≤ V` and a linear equivalence `e : V ≃ₗ[k] H × W` identifying `H` with the
first factor (`∀ h : H, e h = (h, 0)`), the pointwise fixer
`fixingSubgroup (Module.End k V)ˣ (H : Set V)` is parametrized bijectively by
`(Module.End k W)ˣ × (W →ₗ[k] H)` via block upper triangular automorphisms
(`LinearEquiv.fixingSubgroupEquivProd`), obtained by restricting `Submodule.stabilizerBlockEquiv`
to automorphisms whose `H`-block is `1`. Its determinant equals the determinant of the `W`-block
(`LinearEquiv.det_fixingSubgroupEquivProd`).

## Main definitions and results

* `LinearEquiv.fixingSubgroupEquivProd`: bijection
  `((Module.End k W)ˣ × (W →ₗ[k] H)) ≃ fixingSubgroup (Module.End k V)ˣ (H : Set V)`.
* `LinearEquiv.coe_fixingSubgroupEquivProd_apply`,
  `LinearEquiv.fixingSubgroupEquivProd_symm_apply_fst`,
  `LinearEquiv.fixingSubgroupEquivProd_symm_apply_snd`: characterizing lemmas.
* `LinearEquiv.det_fixingSubgroupEquivProd`: determinant formula.
-/

public section

open scoped Pointwise

namespace LinearEquiv

section FixingSubgroup

variable {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {H : Submodule k V}

/-- The complement `Z = e.symm ({0} × W)` of `H` induced by `e : V ≃ₗ[k] H × W`, together with
`IsCompl H Z` and the linear equivalence `W ≃ₗ[k] Z`. -/
private lemma exists_isCompl_equiv (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0)) :
    ∃ (Z : Submodule k V) (hHZ : IsCompl H Z) (eW : W ≃ₗ[k] Z),
      ∀ (h : H) (w : W), (H.prodEquivOfIsCompl Z hHZ) (h, eW w) = e.symm (h, w) := by
  let j : W →ₗ[k] V := e.symm.toLinearMap.comp (LinearMap.inr k H W)
  have hj : Function.Injective j := e.symm.injective.comp fun _ _ h ↦ by simpa using h
  have hH : (LinearMap.range (LinearMap.inl k H W)).map e.symm.toLinearMap = H := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap]
    exact ⟨fun ⟨_, ⟨h, rfl⟩, hv⟩ ↦ by simp [← hv, e.symm_apply_eq.mpr (he h).symm],
      fun hv ↦ ⟨(⟨v, hv⟩, 0), ⟨⟨v, hv⟩, rfl⟩, e.symm_apply_eq.mpr (he ⟨v, hv⟩).symm⟩⟩
  have hHZ : IsCompl H (LinearMap.range j) := by
    have hc := (Submodule.orderIsoMapComap e.symm).isCompl (LinearMap.isCompl_range_inl_inr (R := k)
      (M := H) (M₂ := W))
    simpa [Submodule.orderIsoMapComap_apply, hH, ← LinearMap.range_comp, j] using hc
  refine ⟨LinearMap.range j, hHZ, LinearEquiv.ofInjective j hj, fun h w ↦ e.injective ?_⟩
  rw [Submodule.coe_prodEquivOfIsCompl', map_add, he, LinearEquiv.ofInjective_apply]
  simp [j]

/-- Forward map of `fixingSubgroupEquivProd`: conjugates `blockTriangularUnit 1 g x` along `e`. -/
private noncomputable def fixingBlockParam (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0))
    (p : (Module.End k W)ˣ × (W →ₗ[k] H)) : fixingSubgroup (Module.End k V)ˣ (H : Set V) :=
  ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv
    (e ≪≫ₗ LinearMap.GeneralLinearGroup.toLinearEquiv
      (Module.End.blockTriangularUnit (1 : (Module.End k H)ˣ) p.fst p.snd) ≪≫ₗ e.symm),
   (mem_fixingSubgroup_iff _).mpr fun v hv ↦ by
     simp [Units.smul_def, he ⟨v, hv⟩, e.symm_apply_eq.mpr (he ⟨v, hv⟩).symm]⟩

/-- The `e`-conjugate of `blockTriangularUnit 1 g x` equals `Submodule.blockUnit` on the induced
complement `Z ≃ₗ[k] W`. -/
private lemma fixingBlockParam_eq_blockUnit (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0))
    {Z : Submodule k V} (hHZ : IsCompl H Z) (eW : W ≃ₗ[k] Z)
    (heW : ∀ (h : H) (w : W), (H.prodEquivOfIsCompl Z hHZ) (h, eW w) = e.symm (h, w))
    (g : (Module.End k W)ˣ) (x : W →ₗ[k] H) :
    (fixingBlockParam e he (g, x)).val =
      Submodule.blockUnit hHZ 1
        (LinearMap.GeneralLinearGroup.ofLinearEquiv
          (eW.symm ≪≫ₗ LinearMap.GeneralLinearGroup.toLinearEquiv g ≪≫ₗ eW))
        (x.comp eW.symm.toLinearMap) := by
  have hprod (h : H) (w : W) : (H.prodEquivOfIsCompl Z hHZ).symm (e.symm (h, w)) = (h, eW w) :=
    (H.prodEquivOfIsCompl Z hHZ).symm_apply_eq.mpr (heW h w).symm
  refine Units.ext (LinearMap.ext fun v ↦ ?_)
  obtain ⟨⟨h, w⟩, rfl⟩ := e.symm.surjective v
  rw [Submodule.blockUnit_apply, hprod]
  simp [fixingBlockParam, heW]

/-- Injectivity of `fixingBlockParam`, transported from `Submodule.stabilizerBlockEquiv`. -/
private lemma fixingBlockParam_injective (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0)) :
    Function.Injective (fixingBlockParam e he) := by
  obtain ⟨Z, hHZ, eW, heW⟩ := exists_isCompl_equiv e he
  let φ (g : (Module.End k W)ˣ) : (Module.End k Z)ˣ :=
    LinearMap.GeneralLinearGroup.ofLinearEquiv
      (eW.symm ≪≫ₗ LinearMap.GeneralLinearGroup.toLinearEquiv g ≪≫ₗ eW)
  intro p q hpq
  -- Identify both images as `Submodule.stabilizerBlockEquiv hHZ` triples with `H`-block `1`.
  have hval : (Submodule.stabilizerBlockEquiv hHZ (1, φ p.fst, p.snd.comp eW.symm.toLinearMap)
      : (Module.End k V)ˣ) =
      Submodule.stabilizerBlockEquiv hHZ (1, φ q.fst, q.snd.comp eW.symm.toLinearMap) := by
    rw [Submodule.coe_stabilizerBlockEquiv_apply, Submodule.coe_stabilizerBlockEquiv_apply,
      ← fixingBlockParam_eq_blockUnit e he hHZ eW heW,
      ← fixingBlockParam_eq_blockUnit e he hHZ eW heW]
    exact congrArg Subtype.val hpq
  have hinj := (Submodule.stabilizerBlockEquiv hHZ).injective (Subtype.ext hval)
  refine Prod.ext (Units.ext <| LinearMap.ext fun w ↦ ?_) (LinearMap.ext fun w ↦ ?_)
  · exact eW.injective
      (by simpa [φ] using congrArg (fun t ↦ (t.2.1 : Module.End k Z) (eW w)) hinj)
  · simpa using congrArg (fun t ↦ t.2.2 (eW w)) hinj

/-- Surjectivity of `fixingBlockParam`, by restricting `Submodule.stabilizerBlockEquiv` to
automorphisms whose `H`-block is `1`. -/
private lemma fixingBlockParam_surjective (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0)) :
    Function.Surjective (fixingBlockParam e he) := by
  obtain ⟨Z, hHZ, eW, heW⟩ := exists_isCompl_equiv e he
  rintro ⟨u, hu⟩
  -- Every pointwise fixer of `H` stabilizes `H` as a submodule.
  have hstab : u ∈ MulAction.stabilizer (Module.End k V)ˣ H := by
    rw [MulAction.mem_stabilizer_iff]; ext v
    refine ⟨fun ⟨w, hw, h⟩ ↦ ?_, fun hv ↦ ⟨v, hv, (mem_fixingSubgroup_iff _).mp hu v hv⟩⟩
    have hfix : (u : Module.End k V) w = w := (mem_fixingSubgroup_iff _).mp hu w hw
    simpa [← h, Units.smul_def, hfix] using hw
  obtain ⟨⟨a, b, y⟩, haby⟩ := (Submodule.stabilizerBlockEquiv hHZ).surjective ⟨u, hstab⟩
  have hu_eq : Submodule.blockUnit hHZ a b y = u := by
    simpa [Submodule.coe_stabilizerBlockEquiv_apply] using congrArg Subtype.val haby
  -- Pointwise fixation of `H` forces the `H`-block `a` to be `1`.
  have ha : a = 1 := Units.ext <| LinearMap.ext fun h ↦ by
    have h1 := congrArg (fun g : (Module.End k V)ˣ ↦ (g : Module.End k V) (h : V)) hu_eq
    have hfix : (u : Module.End k V) (h : V) = h := (mem_fixingSubgroup_iff _).mp hu h h.property
    rw [Submodule.blockUnit_apply, Submodule.prodEquivOfIsCompl_symm_apply_left, hfix] at h1
    exact Subtype.ext (by simpa [Submodule.coe_prodEquivOfIsCompl'] using h1)
  subst ha
  refine ⟨(LinearMap.GeneralLinearGroup.ofLinearEquiv
      (eW ≪≫ₗ LinearMap.GeneralLinearGroup.toLinearEquiv b ≪≫ₗ eW.symm),
      y.comp eW.toLinearMap), Subtype.ext ?_⟩
  dsimp only
  rw [fixingBlockParam_eq_blockUnit e he hHZ eW heW, ← hu_eq]
  congr 1
  · exact Units.ext (LinearMap.ext fun z ↦ by simp)
  · exact LinearMap.ext fun z ↦ by simp

/-- Bijectivity of `fixingBlockParam`. -/
private lemma fixingBlockParam_bijective (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0)) :
    Function.Bijective (fixingBlockParam e he) :=
  ⟨fixingBlockParam_injective e he, fixingBlockParam_surjective e he⟩

/-- Given `e : V ≃ₗ[k] H × W` identifying `H` with the first factor, the pointwise fixer
`fixingSubgroup (Module.End k V)ˣ (H : Set V)` is parametrized bijectively by
`(Module.End k W)ˣ × (W →ₗ[k] H)` via block upper triangular automorphisms, obtained by restricting
`Submodule.stabilizerBlockEquiv` to automorphisms with `H`-block equal to `1`. -/
noncomputable def fixingSubgroupEquivProd (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0)) :
    ((Module.End k W)ˣ × (W →ₗ[k] H)) ≃ fixingSubgroup (Module.End k V)ˣ (H : Set V) :=
  Equiv.ofBijective (fixingBlockParam e he) (fixingBlockParam_bijective e he)

/-- Underlying endomorphism of `e.fixingSubgroupEquivProd he p`. -/
@[simp]
theorem coe_fixingSubgroupEquivProd_apply (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0))
    (p : (Module.End k W)ˣ × (W →ₗ[k] H)) :
    ((e.fixingSubgroupEquivProd he p).val : Module.End k V) =
      e.symm.conj (Module.End.blockTriangular (1 : Module.End k H) p.fst.val p.snd) := by
  simp only [fixingSubgroupEquivProd, Equiv.coe_ofBijective]
  ext v
  simp [fixingBlockParam, LinearEquiv.conj_apply]

/-- Conjugating `u ∈ fixingSubgroup` by `e` yields the block upper triangular endomorphism
with blocks `1`, `((e.fixingSubgroupEquivProd he).symm u).fst`, and `.snd`. -/
private lemma conj_eq_blockTriangular_fixingSubgroupEquivProd_symm
    (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0))
    (u : fixingSubgroup (Module.End k V)ˣ (H : Set V)) :
    e.conj (u.val : Module.End k V) =
      Module.End.blockTriangular (1 : Module.End k H)
        ((e.fixingSubgroupEquivProd he).symm u).fst.val
        ((e.fixingSubgroupEquivProd he).symm u).snd := by
  have h := congrArg (fun g : fixingSubgroup (Module.End k V)ˣ (H : Set V) ↦
    (g.val : Module.End k V)) ((e.fixingSubgroupEquivProd he).apply_symm_apply u)
  rw [coe_fixingSubgroupEquivProd_apply] at h
  ext p <;> simp [← h, LinearEquiv.conj_apply]

/-- The `W`-block of `(e.fixingSubgroupEquivProd he).symm u`. -/
@[simp]
theorem fixingSubgroupEquivProd_symm_apply_fst (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0))
    (u : fixingSubgroup (Module.End k V)ˣ (H : Set V)) :
    (((e.fixingSubgroupEquivProd he).symm u).fst : Module.End k W) =
      (LinearMap.snd k H W).comp ((e.conj u.val.val).comp (LinearMap.inr k H W)) := by
  ext w
  rw [conj_eq_blockTriangular_fixingSubgroupEquivProd_symm e he u]
  simp

/-- The `W →ₗ[k] H` shear block of `(e.fixingSubgroupEquivProd he).symm u`. -/
@[simp]
theorem fixingSubgroupEquivProd_symm_apply_snd (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0))
    (u : fixingSubgroup (Module.End k V)ˣ (H : Set V)) :
    ((e.fixingSubgroupEquivProd he).symm u).snd =
      (LinearMap.fst k H W).comp ((e.conj u.val.val).comp (LinearMap.inr k H W)) := by
  ext w
  rw [conj_eq_blockTriangular_fixingSubgroupEquivProd_symm e he u]
  simp

end FixingSubgroup

/-- The determinant of `e.fixingSubgroupEquivProd he (g, x)` equals the determinant of its
quotient-block automorphism `g : (Module.End k W)ˣ`. -/
theorem det_fixingSubgroupEquivProd {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] [AddCommGroup W] [Module k W] {H : Submodule k V}
    (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0)) (g : (Module.End k W)ˣ) (x : W →ₗ[k] H) :
    LinearMap.det ((e.fixingSubgroupEquivProd he (g, x)).val : Module.End k V) =
      LinearMap.det (g : Module.End k W) := by
  have : Module.Finite k W :=
    Module.Finite.of_surjective ((LinearMap.snd k H W).comp e.toLinearMap)
      fun w ↦ ⟨e.symm (0, w), by simp⟩
  rw [coe_fixingSubgroupEquivProd_apply, LinearEquiv.conj_apply, LinearMap.comp_assoc,
    LinearMap.det_conj, Module.End.det_blockTriangular, map_one, one_mul]

end LinearEquiv
