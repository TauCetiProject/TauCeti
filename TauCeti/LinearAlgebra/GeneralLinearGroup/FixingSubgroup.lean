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
  let Z : Submodule k V := LinearMap.range j
  have hHZ : IsCompl H Z := by
    refine ⟨Submodule.disjoint_def.mpr fun v hvH hvZ ↦ ?_, ?_⟩
    · rcases hvZ with ⟨w, rfl⟩
      have h0 : e (j w) = (⟨j w, hvH⟩, 0) := he ⟨j w, hvH⟩
      have h1 : e (j w) = (0, w) := by simp [j]
      have hw : w = 0 := congrArg Prod.snd (h1.symm.trans h0)
      simp [j, hw]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hv : v = ((e v).1 : V) + j (e v).2 := e.injective (by simp [he, j])
      rw [hv]
      exact Submodule.add_mem_sup (e v).1.property ⟨(e v).2, rfl⟩
  refine ⟨Z, hHZ, LinearEquiv.ofInjective j hj, fun h w ↦ e.injective ?_⟩
  have hjw : ((LinearEquiv.ofInjective j hj w : Z) : V) = j w := rfl
  rw [Submodule.coe_prodEquivOfIsCompl', map_add, he, hjw]
  simp [j]

/-- Given `e : V ≃ₗ[k] H × W` identifying `H` with the first factor, the pointwise fixer
`fixingSubgroup (Module.End k V)ˣ (H : Set V)` is parametrized bijectively by
`(Module.End k W)ˣ × (W →ₗ[k] H)` via block upper triangular automorphisms, obtained by restricting
`Submodule.stabilizerBlockEquiv` to automorphisms with `H`-block equal to `1`. -/
noncomputable def fixingSubgroupEquivProd (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0)) :
    ((Module.End k W)ˣ × (W →ₗ[k] H)) ≃ fixingSubgroup (Module.End k V)ˣ (H : Set V) :=
  Equiv.ofBijective
    (fun p ↦
      ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv
        (e ≪≫ₗ LinearMap.GeneralLinearGroup.toLinearEquiv
          (Module.End.blockTriangularUnit (1 : (Module.End k H)ˣ) p.fst p.snd) ≪≫ₗ e.symm),
       (mem_fixingSubgroup_iff _).mpr fun v hv ↦ by
         simp [Units.smul_def, he ⟨v, hv⟩, e.symm_apply_eq.mpr (he ⟨v, hv⟩).symm]⟩)
    (by
      obtain ⟨Z, hHZ, eW, heW⟩ := exists_isCompl_equiv e he
      have hprod (h : H) (w : W) :
          (H.prodEquivOfIsCompl Z hHZ).symm (e.symm (h, w)) = (h, eW w) :=
        (H.prodEquivOfIsCompl Z hHZ).symm_apply_eq.mpr (heW h w).symm
      let φ (g : (Module.End k W)ˣ) : (Module.End k Z)ˣ :=
        LinearMap.GeneralLinearGroup.ofLinearEquiv
          (eW.symm ≪≫ₗ LinearMap.GeneralLinearGroup.toLinearEquiv g ≪≫ₗ eW)
      have hblock (g : (Module.End k W)ˣ) (x : W →ₗ[k] H) :
          LinearMap.GeneralLinearGroup.ofLinearEquiv
              (e ≪≫ₗ LinearMap.GeneralLinearGroup.toLinearEquiv
                (Module.End.blockTriangularUnit (1 : (Module.End k H)ˣ) g x) ≪≫ₗ e.symm) =
            Submodule.blockUnit hHZ 1 (φ g) (x.comp eW.symm.toLinearMap) := by
        refine Units.ext (LinearMap.ext fun v ↦ ?_)
        obtain ⟨⟨h, w⟩, rfl⟩ := e.symm.surjective v
        rw [Submodule.blockUnit_apply, hprod]
        simp [φ, heW]
      refine ⟨fun p q hpq ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
      · have hval : (Submodule.stabilizerBlockEquiv hHZ (1, φ p.fst, p.snd.comp eW.symm.toLinearMap)
            : (Module.End k V)ˣ) =
            Submodule.stabilizerBlockEquiv hHZ (1, φ q.fst, q.snd.comp eW.symm.toLinearMap) := by
          simp only [Submodule.coe_stabilizerBlockEquiv_apply, ← hblock]
          exact congrArg Subtype.val hpq
        have hinj := (Submodule.stabilizerBlockEquiv hHZ).injective (Subtype.ext hval)
        refine Prod.ext (Units.ext <| LinearMap.ext fun w ↦ ?_) (LinearMap.ext fun w ↦ ?_)
        · exact eW.injective
            (by simpa [φ] using congrArg (fun t ↦ (t.2.1 : Module.End k Z) (eW w)) hinj)
        · simpa using congrArg (fun t ↦ t.2.2 (eW w)) hinj
      · have hstab : u ∈ MulAction.stabilizer (Module.End k V)ˣ H := by
          rw [MulAction.mem_stabilizer_iff]; ext v
          refine ⟨fun ⟨w, hw, h⟩ ↦ ?_, fun hv ↦ ⟨v, hv, (mem_fixingSubgroup_iff _).mp hu v hv⟩⟩
          have hfix : (u : Module.End k V) w = w := (mem_fixingSubgroup_iff _).mp hu w hw
          simpa [← h, Units.smul_def, hfix] using hw
        obtain ⟨⟨a, b, y⟩, haby⟩ := (Submodule.stabilizerBlockEquiv hHZ).surjective ⟨u, hstab⟩
        have hu_eq : Submodule.blockUnit hHZ a b y = u := by
          simpa [Submodule.coe_stabilizerBlockEquiv_apply] using congrArg Subtype.val haby
        have ha : a = 1 := Units.ext <| LinearMap.ext fun h ↦ by
          have h1 := congrArg (fun g : (Module.End k V)ˣ ↦ (g : Module.End k V) (h : V)) hu_eq
          have hfix : (u : Module.End k V) (h : V) = h :=
            (mem_fixingSubgroup_iff _).mp hu h h.property
          rw [Submodule.blockUnit_apply, Submodule.prodEquivOfIsCompl_symm_apply_left, hfix] at h1
          exact Subtype.ext (by simpa [Submodule.coe_prodEquivOfIsCompl'] using h1)
        subst ha
        refine ⟨(LinearMap.GeneralLinearGroup.ofLinearEquiv
            (eW ≪≫ₗ LinearMap.GeneralLinearGroup.toLinearEquiv b ≪≫ₗ eW.symm),
            y.comp eW.toLinearMap), Subtype.ext ?_⟩
        dsimp only
        rw [hblock, ← hu_eq]
        congr 1
        · exact Units.ext (LinearMap.ext fun z ↦ by simp [φ])
        · exact LinearMap.ext fun z ↦ by simp)

/-- Underlying endomorphism of `e.fixingSubgroupEquivProd he p`. -/
@[simp]
theorem coe_fixingSubgroupEquivProd_apply (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0))
    (p : (Module.End k W)ˣ × (W →ₗ[k] H)) :
    ((e.fixingSubgroupEquivProd he p).val : Module.End k V) =
      e.symm.conj (Module.End.blockTriangular (1 : Module.End k H) p.fst.val p.snd) := by
  ext v
  simp [fixingSubgroupEquivProd, LinearEquiv.conj_apply]

/-- The `W`-block of `(e.fixingSubgroupEquivProd he).symm u`. -/
@[simp]
theorem fixingSubgroupEquivProd_symm_apply_fst (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0))
    (u : fixingSubgroup (Module.End k V)ˣ (H : Set V)) :
    (((e.fixingSubgroupEquivProd he).symm u).fst : Module.End k W) =
      (LinearMap.snd k H W).comp ((e.conj u.val.val).comp (LinearMap.inr k H W)) := by
  have h := congrArg (fun g : fixingSubgroup (Module.End k V)ˣ (H : Set V) ↦
    (g.val : Module.End k V)) ((e.fixingSubgroupEquivProd he).apply_symm_apply u)
  rw [coe_fixingSubgroupEquivProd_apply] at h
  ext w
  simpa [LinearEquiv.conj_apply] using
    congrArg (fun f : Module.End k V ↦ (e (f (e.symm (0, w)))).2) h

/-- The `W →ₗ[k] H` shear block of `(e.fixingSubgroupEquivProd he).symm u`. -/
@[simp]
theorem fixingSubgroupEquivProd_symm_apply_snd (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0))
    (u : fixingSubgroup (Module.End k V)ˣ (H : Set V)) :
    ((e.fixingSubgroupEquivProd he).symm u).snd =
      (LinearMap.fst k H W).comp ((e.conj u.val.val).comp (LinearMap.inr k H W)) := by
  have h := congrArg (fun g : fixingSubgroup (Module.End k V)ˣ (H : Set V) ↦
    (g.val : Module.End k V)) ((e.fixingSubgroupEquivProd he).apply_symm_apply u)
  rw [coe_fixingSubgroupEquivProd_apply] at h
  ext w
  simpa [LinearEquiv.conj_apply] using
    congrArg (fun f : Module.End k V ↦ (e (f (e.symm (0, w)))).1) h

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
