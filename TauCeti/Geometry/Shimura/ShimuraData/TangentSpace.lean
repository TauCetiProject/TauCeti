/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Geometry.Shimura.ShimuraData.AdjointHodge
public import TauCeti.Geometry.Symplectic.AlmostComplex
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Dominant

/-!
# The complex structure on the tangent space of a Shimura conjugacy class

Let `G` be a real affine group with coordinate algebra `H` and Lie algebra `𝔤`, and let
`h : S → G` be a homomorphism from the Deligne torus. The stabilizer of `h` under conjugation by
`G(ℝ)` is the centralizer of `h`, whose Lie algebra is the subalgebra `𝔨` of `𝔤` fixed by `Ad ∘ h`.
The orbit of `h` therefore has the quotient `𝔤 ⧸ 𝔨` as the algebraic model of its tangent space
at `h`. This file constructs that quotient and, when `h` satisfies Shimura's axiom SV1, its
complex structure.

Under SV1 the complexified Lie algebra is `𝔤^{-1,1} ⊕ 𝔤^{0,0} ⊕ 𝔤^{1,-1}`, and `𝔤^{0,0}` is the
complexification of `𝔨`. The operator `Ad h(e^{πi/4})` acts on the three summands by `i`, `1` and
`-i`, so it squares to `-1` on `𝔤 ⧸ 𝔨`. The resulting complex structure is the one for which the
natural map from `𝔤 ⧸ 𝔨` to `𝔤_ℂ ⧸ F⁰` is complex linear, where `F⁰ = 𝔤^{0,0} ⊕ 𝔤^{1,-1}`. It is
natural in `G`, and conjugation by `G(ℝ)` preserves it.

Only the linear algebra at a point is treated here: the orbit is not given a manifold structure,
and `𝔤 ⧸ 𝔨` is not compared with a tangent space in the sense of differential geometry.

## Main declarations

* `TauCeti.DeligneTorus.OrbitTangentSpace`: the quotient `𝔤 ⧸ 𝔨`, where `𝔨` is
  `TauCeti.DeligneTorus.centralizerLieSubalgebra`.
* `TauCeti.DeligneTorus.HasShimuraAdjointHodgeTypes.complexStructure`: its complex structure
  under SV1.
* `TauCeti.DeligneTorus.HasShimuraAdjointHodgeTypes.orbitTangentSpaceEquiv`: the comparison with
  `𝔤_ℂ ⧸ F⁰`, which characterizes the complex structure by
  `TauCeti.DeligneTorus.HasShimuraAdjointHodgeTypes.eq_complexStructure_iff`.
* `TauCeti.DeligneTorus.HasShimuraAdjointHodgeTypes.lie_mem_F_zero`: `F⁰` is closed under the
  Lie bracket.
* `TauCeti.DeligneTorus.orbitTangentMap` and `TauCeti.DeligneTorus.orbitTangentConjEquiv`: the
  maps induced by a homomorphism of groups and by conjugation, with their complex linearity.

## References

* J. S. Milne, *Introduction to Shimura varieties*, Theorem 1.21 and §5.
* P. Deligne, *Variétés de Shimura: interprétation modulaire, et techniques de construction de
  modèles canoniques*, §1.1.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.DeligneTorus

variable {H : CommHopfAlgCat ℝ} [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ H)]

local notation "𝔤" => Module.Dual ℝ (Bialgebra.CotangentSpace ℝ H)

/-- The quotient of `𝔤` by the Lie algebra centralizing `h`: the algebraic model of the tangent
space at `h` of the orbit of `h` under conjugation by `G(ℝ)`. -/
abbrev OrbitTangentSpace (h : H ⟶ CommHopfAlgCat.of ℝ S) : Type _ :=
  𝔤 ⧸ (centralizerLieSubalgebra h).toSubmodule

/-- The conjugation orbits for a commutative group have zero tangent space. -/
instance subsingleton_orbitTangentSpace_of_isCocomm [_root_.Coalgebra.IsCocomm ℝ H]
    (h : H ⟶ CommHopfAlgCat.of ℝ S) : Subsingleton (OrbitTangentSpace h) :=
  Submodule.Quotient.subsingleton_iff.2 <| by simp

/-- The real point `e^{πi/4}` of the Deligne torus. Its square is `i`, and it acts as `i` on vectors
of type `(-1, 1)`. -/
noncomputable def eighthRootPoint : WithConv (S →ₐ[ℝ] ℝ) :=
  realPointsMulEquiv.symm
    (Units.mk0 (Complex.exp (Real.pi / 4 * Complex.I)) (Complex.exp_ne_zero _))

/-- The complex number corresponding to `eighthRootPoint` is `e^{πi/4}`. -/
@[simp]
theorem coe_realPointsMulEquiv_eighthRootPoint :
    (realPointsMulEquiv eighthRootPoint : ℂ) = Complex.exp (Real.pi / 4 * Complex.I) := by
  rw [eighthRootPoint, MulEquiv.apply_symm_apply, Units.val_mk0]

/-- The character of type `(p, q)` takes the value `e^{πi/4}^(q - p)` at `eighthRootPoint`. -/
private theorem eighthRootPoint_character (p q : ℤ) :
    ((realPointsMulEquiv eighthRootPoint ^ (-p) *
      star (realPointsMulEquiv eighthRootPoint) ^ (-q) : ℂˣ) : ℂ) =
      Complex.exp (Real.pi / 4 * Complex.I) ^ (q - p) := by
  have hstar : star (Complex.exp (Real.pi / 4 * Complex.I)) =
      (Complex.exp (Real.pi / 4 * Complex.I))⁻¹ := by
    simp [← Complex.exp_conj, ← Complex.exp_neg, Complex.conj_ofNat]
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.coe_star,
    coe_realPointsMulEquiv_eighthRootPoint, hstar, inv_zpow']
  rw [← zpow_add₀ (Complex.exp_ne_zero _)]
  congr 1
  omega

/-- The point `e^{πi/4}` acts on the adjoint Hodge component of type `(p, -p)` by `i^(-p)`. -/
theorem baseChange_adjointRealAction_eighthRootPoint_of_mem
    {h : H ⟶ CommHopfAlgCat.of ℝ S} {p : ℤ} {v : ℂ ⊗[ℝ] 𝔤}
    (hv : v ∈ adjointHodgeComponent h p (-p)) :
    (adjointRealAction h eighthRootPoint).baseChange ℂ v = Complex.I ^ (-p) • v := by
  rw [baseChange_adjointRealAction_of_mem_adjointHodgeComponent h _ hv, eighthRootPoint_character,
    show -p - p = 2 * -p by omega, zpow_mul, zpow_ofNat, ← Complex.exp_natCast_mul]
  rw [show ((2 : ℕ) : ℂ) * (Real.pi / 4 * Complex.I) = Real.pi / 2 * Complex.I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

namespace HasShimuraAdjointHodgeTypes

variable {h : H ⟶ CommHopfAlgCat.of ℝ S}

/-- Under SV1 the components of types `(-1, 1)`, `(0, 0)` and `(1, -1)` span `𝔤_ℂ`. -/
theorem sup_eq_top (hh : HasShimuraAdjointHodgeTypes h) :
    adjointHodgeComponent h (-1) 1 ⊔ adjointHodgeComponent h 0 0 ⊔ adjointHodgeComponent h 1 (-1) =
      ⊤ := by
  rw [eq_top_iff, ← hh.isHodgeDecomposition.iSup_eq_top]
  refine iSup_le fun p ↦ ?_
  by_cases hp : p < -1 ∨ 1 < p
  · rw [(hasShimuraAdjointHodgeTypes_iff h).1 hh p (-p) (.inr hp)]
    exact bot_le
  · obtain rfl | rfl | rfl : p = -1 ∨ p = 0 ∨ p = 1 := by omega
    exacts [le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left, le_sup_right]

/-- Under SV1 a linear map lands in a submodule as soon as it does so on the three possible
adjoint Hodge components. -/
private theorem apply_mem_of_forall_mem {W : Type*} [AddCommGroup W] [Module ℂ W]
    (hh : HasShimuraAdjointHodgeTypes h) (f : ℂ ⊗[ℝ] 𝔤 →ₗ[ℂ] W) (P : Submodule ℂ W)
    (h₁ : ∀ v ∈ adjointHodgeComponent h (-1) 1, f v ∈ P)
    (h₂ : ∀ v ∈ adjointHodgeComponent h 0 0, f v ∈ P)
    (h₃ : ∀ v ∈ adjointHodgeComponent h 1 (-1), f v ∈ P) (v : ℂ ⊗[ℝ] 𝔤) : f v ∈ P := by
  have : (⊤ : Submodule ℂ (ℂ ⊗[ℝ] 𝔤)) ≤ P.comap f := by
    rw [← hh.sup_eq_top]
    exact sup_le (sup_le h₁ h₂) h₃
  exact this Submodule.mem_top

/-- Under SV1 the square of `Ad h(e^{πi/4})` is `-1` modulo the centralizing subalgebra. -/
theorem adjointRealAction_eighthRootPoint_sq_add_mem (hh : HasShimuraAdjointHodgeTypes h) (X : 𝔤) :
    adjointRealAction h eighthRootPoint (adjointRealAction h eighthRootPoint X) + X ∈
      centralizerLieSubalgebra h := by
  let T := (adjointRealAction h eighthRootPoint).baseChange ℂ
  rw [mem_centralizerLieSubalgebra_iff_one_tmul_mem]
  have := hh.apply_mem_of_forall_mem (T ∘ₗ T + LinearMap.id) (adjointHodgeComponent h 0 0)
    (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun v hv ↦ ?_) (1 ⊗ₜ X)
  · simpa [T, TensorProduct.tmul_add] using this
  all_goals
    simp only [T, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
  · have := baseChange_adjointRealAction_eighthRootPoint_of_mem (h := h) (p := -1) hv
    simp only [this, map_smul, smul_smul]
    simp
  · have := baseChange_adjointRealAction_eighthRootPoint_of_mem (h := h) (p := 0) hv
    simp only [this, map_smul]
    simpa using add_mem hv hv
  · have := baseChange_adjointRealAction_eighthRootPoint_of_mem (h := h) (p := 1) hv
    simp only [this, map_smul, smul_smul]
    simp

/-- The complex structure on `𝔤 ⧸ 𝔨` under SV1, induced by `Ad h(e^{πi/4})`. -/
noncomputable def complexStructure (hh : HasShimuraAdjointHodgeTypes h) :
    AlmostComplexStructure (OrbitTangentSpace h) :=
  .ofLinearMap ((centralizerLieSubalgebra h).toSubmodule.mapQ _
    (adjointRealAction h eighthRootPoint) fun X hX ↦ by
      simpa [mem_centralizerLieSubalgebra_iff.1 hX eighthRootPoint] using hX) fun x ↦ by
    induction x using Submodule.Quotient.induction_on with
    | _ X =>
      rw [Submodule.mapQ_apply, Submodule.mapQ_apply, eq_neg_iff_add_eq_zero,
        ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
      exact hh.adjointRealAction_eighthRootPoint_sq_add_mem X

/-- The complex structure sends the class of `X` to the class of `Ad h(e^{πi/4}) X`. -/
@[simp]
theorem complexStructure_mk (hh : HasShimuraAdjointHodgeTypes h) (X : 𝔤) :
    hh.complexStructure (Submodule.Quotient.mk X) =
      Submodule.Quotient.mk (adjointRealAction h eighthRootPoint X) := by
  rw [complexStructure, AlmostComplexStructure.ofLinearMap_apply, Submodule.mapQ_apply]

/-- The real Hodge structure of weight zero on `𝔤` given by the adjoint Hodge components. -/
noncomputable def hodgeStructure (hh : HasShimuraAdjointHodgeTypes h) :
    Hodge.HodgeStructureOn (ℂ ⊗[ℝ] 𝔤) (Hodge.complexificationConjugation 𝔤) 0 :=
  .ofDecomposition hh.isHodgeDecomposition

/-- The pieces of the Hodge structure on `𝔤` are the adjoint Hodge components. -/
@[simp]
theorem hodgeStructure_piece (hh : HasShimuraAdjointHodgeTypes h) (p : ℤ) :
    hh.hodgeStructure.piece p = adjointHodgeComponent h p (-p) :=
  Hodge.HodgeStructureOn.ofDecomposition_piece _ p

/-- Under SV1, `F⁰` is the sum of the components of types `(0, 0)` and `(1, -1)`. -/
theorem hodgeStructure_F_zero (hh : HasShimuraAdjointHodgeTypes h) :
    hh.hodgeStructure.F 0 = adjointHodgeComponent h 0 0 ⊔ adjointHodgeComponent h 1 (-1) := by
  rw [hodgeStructure, Hodge.HodgeStructureOn.ofDecomposition_F]
  refine le_antisymm (iSup₂_le fun p hp ↦ ?_)
    (sup_le (le_iSup₂_of_le 0 le_rfl le_rfl) (le_iSup₂_of_le 1 zero_le_one le_rfl))
  by_cases hp1 : 1 < p
  · rw [(hasShimuraAdjointHodgeTypes_iff h).1 hh p (-p) (.inr (.inr hp1))]
    exact bot_le
  · obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    exacts [le_sup_left, le_sup_right]

/-- Under SV1 the component of type `(-1, 1)` is a complement of `F⁰`. -/
theorem isCompl_adjointHodgeComponent_F_zero (hh : HasShimuraAdjointHodgeTypes h) :
    IsCompl (adjointHodgeComponent h (-1) 1) (hh.hodgeStructure.F 0) := by
  refine ⟨?_, codisjoint_iff.2 ?_⟩
  · rw [hodgeStructure_F_zero]
    have := hh.isHodgeDecomposition.iSupIndep (-1)
    refine this.mono_right (sup_le ?_ ?_)
    · exact le_iSup₂_of_le 0 (by decide) le_rfl
    · exact le_iSup₂_of_le 1 (by decide) le_rfl
  · rw [hodgeStructure_F_zero, ← sup_assoc, hh.sup_eq_top]

/-- Under SV1, `F⁰` is closed under the Lie bracket. -/
theorem lie_mem_F_zero (hh : HasShimuraAdjointHodgeTypes h) {v w : ℂ ⊗[ℝ] 𝔤}
    (hv : v ∈ hh.hodgeStructure.F 0) (hw : w ∈ hh.hodgeStructure.F 0) :
    ⁅v, w⁆ ∈ hh.hodgeStructure.F 0 := by
  rw [hodgeStructure_F_zero, Submodule.mem_sup] at hv hw
  obtain ⟨a, ha, b, hb, rfl⟩ := hv
  obtain ⟨c, hc, d, hd, rfl⟩ := hw
  have hbd : ⁅b, d⁆ = 0 := by
    simpa [(hasShimuraAdjointHodgeTypes_iff h).1 hh] using lie_mem_adjointHodgeComponent hb hd
  rw [hodgeStructure_F_zero, add_lie, lie_add, lie_add, hbd, add_zero, add_assoc]
  exact Submodule.add_mem_sup (by simpa using lie_mem_adjointHodgeComponent ha hc)
    (add_mem (by simpa using lie_mem_adjointHodgeComponent ha hd)
      (by simpa using lie_mem_adjointHodgeComponent hb hc))

/-- Under SV1 the component of type `(-1, 1)` is an abelian subalgebra. -/
theorem lie_eq_zero_of_mem_neg_one_one (hh : HasShimuraAdjointHodgeTypes h) {v w : ℂ ⊗[ℝ] 𝔤}
    (hv : v ∈ adjointHodgeComponent h (-1) 1) (hw : w ∈ adjointHodgeComponent h (-1) 1) :
    ⁅v, w⁆ = 0 := by
  simpa [(hasShimuraAdjointHodgeTypes_iff h).1 hh] using lie_mem_adjointHodgeComponent hv hw

/-- The real elements of `F⁰` are those of the centralizing subalgebra. -/
theorem one_tmul_mem_F_zero_iff (hh : HasShimuraAdjointHodgeTypes h) {X : 𝔤} :
    (1 : ℂ) ⊗ₜ[ℝ] X ∈ hh.hodgeStructure.F 0 ↔ X ∈ centralizerLieSubalgebra h := by
  have hX := hh.hodgeStructure.mem_piece_iff_of_conj_eq 0 (x := (1 : ℂ) ⊗ₜ[ℝ] X) (by simp)
  rw [hodgeStructure_piece, neg_zero, sub_zero, and_self] at hX
  rw [mem_centralizerLieSubalgebra_iff_one_tmul_mem, hX]

/-- Under SV1 every element of `𝔤_ℂ` is congruent to a real one modulo `F⁰`. -/
theorem exists_one_tmul_sub_mem_F_zero (hh : HasShimuraAdjointHodgeTypes h) (u : ℂ ⊗[ℝ] 𝔤) :
    ∃ X : 𝔤, (1 : ℂ) ⊗ₜ[ℝ] X - u ∈ hh.hodgeStructure.F 0 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
    (hh.isCompl_adjointHodgeComponent_F_zero.sup_eq_top.ge (Submodule.mem_top (x := u)))
  -- The conjugate of `a` has type `(1, -1)`, so `a` is congruent to the real element `a + conj a`.
  obtain ⟨X, hX⟩ := (tmulConj_eq_self_iff 𝔤 (a + tmulConj 𝔤 a)).1 (by
    rw [map_add, tmulConj_tmulConj, add_comm])
  have hconj : tmulConj 𝔤 a ∈ hh.hodgeStructure.F 0 := by
    rw [hodgeStructure_F_zero, ← Hodge.complexificationConjugation_toEquiv_apply]
    exact Submodule.mem_sup_right
      (map_conj_adjointHodgeComponent h (-1) 1 ▸ Submodule.mem_map_of_mem ha)
  refine ⟨X, ?_⟩
  rw [← hX, add_sub_add_left_eq_sub]
  exact sub_mem hconj hb

/-- The inclusion of `𝔤` in `𝔤_ℂ` induces a real linear isomorphism from `𝔤 ⧸ 𝔨` to `𝔤_ℂ ⧸ F⁰`. -/
noncomputable def orbitTangentSpaceEquiv (hh : HasShimuraAdjointHodgeTypes h) :
    OrbitTangentSpace h ≃ₗ[ℝ] (ℂ ⊗[ℝ] 𝔤) ⧸ hh.hodgeStructure.F 0 :=
  let φ : 𝔤 →ₗ[ℝ] (ℂ ⊗[ℝ] 𝔤) ⧸ hh.hodgeStructure.F 0 :=
    (hh.hodgeStructure.F 0).mkQ.restrictScalars ℝ ∘ₗ TensorProduct.mk ℝ ℂ 𝔤 1
  have hker : (centralizerLieSubalgebra h).toSubmodule = LinearMap.ker φ := by
    ext X
    simp [φ, ← hh.one_tmul_mem_F_zero_iff]
  have hsurj : Function.Surjective φ := fun y ↦ by
    induction y using Submodule.Quotient.induction_on with
    | _ u =>
      obtain ⟨X, hX⟩ := hh.exists_one_tmul_sub_mem_F_zero u
      exact ⟨X, (Submodule.Quotient.eq _).2 hX⟩
  (Submodule.quotEquivOfEq _ _ hker).trans (φ.quotKerEquivOfSurjective hsurj)

/-- `orbitTangentSpaceEquiv` sends the class of `X` to the class of `1 ⊗ X`. -/
@[simp]
theorem orbitTangentSpaceEquiv_mk (hh : HasShimuraAdjointHodgeTypes h) (X : 𝔤) :
    hh.orbitTangentSpaceEquiv (Submodule.Quotient.mk X) = Submodule.Quotient.mk (1 ⊗ₜ[ℝ] X) :=
  (rfl)

/-- `orbitTangentSpaceEquiv` carries the complex structure of `𝔤 ⧸ 𝔨` to multiplication by `i`. -/
@[simp]
theorem orbitTangentSpaceEquiv_complexStructure (hh : HasShimuraAdjointHodgeTypes h)
    (x : OrbitTangentSpace h) :
    hh.orbitTangentSpaceEquiv (hh.complexStructure x) =
      Complex.I • hh.orbitTangentSpaceEquiv x := by
  induction x using Submodule.Quotient.induction_on with
  | _ X =>
    rw [complexStructure_mk, orbitTangentSpaceEquiv_mk, orbitTangentSpaceEquiv_mk,
      ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    let T := (adjointRealAction h eighthRootPoint).baseChange ℂ - Complex.I • LinearMap.id
    -- `T` is a scalar on each Hodge component, and that scalar vanishes on `𝔤^{-1,1}`.
    have hT {p : ℤ} {v : ℂ ⊗[ℝ] 𝔤} (hv : v ∈ adjointHodgeComponent h p (-p)) :
        T v = (Complex.I ^ (-p) - Complex.I) • v := by
      simp [T, baseChange_adjointRealAction_eighthRootPoint_of_mem hv, sub_smul]
    have hF := hh.hodgeStructure_F_zero
    have := hh.apply_mem_of_forall_mem T (hh.hodgeStructure.F 0)
      (fun v hv ↦ by simp [hT (p := -1) hv])
      (fun v hv ↦ hT (p := 0) hv ▸ Submodule.smul_mem _ _ (hF ▸ Submodule.mem_sup_left hv))
      (fun v hv ↦ hT (p := 1) hv ▸ Submodule.smul_mem _ _ (hF ▸ Submodule.mem_sup_right hv))
      (1 ⊗ₜ X)
    simpa [T] using this

/-- The complex structure on `𝔤 ⧸ 𝔨` is the only one for which the isomorphism with `𝔤_ℂ ⧸ F⁰` is
complex linear. -/
theorem eq_complexStructure_iff (hh : HasShimuraAdjointHodgeTypes h)
    {J : AlmostComplexStructure (OrbitTangentSpace h)} :
    J = hh.complexStructure ↔
      ∀ x, hh.orbitTangentSpaceEquiv (J x) = Complex.I • hh.orbitTangentSpaceEquiv x := by
  refine ⟨by rintro rfl x; simp, fun hJ ↦ AlmostComplexStructure.ext fun x ↦ ?_⟩
  apply hh.orbitTangentSpaceEquiv.injective
  rw [hJ, orbitTangentSpaceEquiv_complexStructure]

/-- The real dimension of `𝔤 ⧸ 𝔨` is twice the complex dimension of the component of type
`(-1, 1)`. -/
theorem finrank_orbitTangentSpace (hh : HasShimuraAdjointHodgeTypes h) :
    Module.finrank ℝ (OrbitTangentSpace h) =
      2 * Module.finrank ℂ (adjointHodgeComponent h (-1) 1) := by
  rw [hh.orbitTangentSpaceEquiv.finrank_eq, ← Module.finrank_mul_finrank ℝ ℂ,
    Complex.finrank_real_complex, (Submodule.quotientEquivOfIsCompl _ _
      hh.isCompl_adjointHodgeComponent_F_zero.symm).finrank_eq]

/-- The tangent space at `h` is zero exactly when there is no component of type `(-1, 1)`. -/
theorem subsingleton_orbitTangentSpace_iff (hh : HasShimuraAdjointHodgeTypes h) :
    Subsingleton (OrbitTangentSpace h) ↔ adjointHodgeComponent h (-1) 1 = ⊥ := by
  rw [← Module.finrank_eq_zero_iff_of_free ℝ, hh.finrank_orbitTangentSpace]
  simp

end HasShimuraAdjointHodgeTypes

section Functoriality

variable {K : CommHopfAlgCat ℝ} [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ K)]

/-- The map of tangent spaces induced by a group homomorphism with coordinate map `f`. -/
noncomputable def orbitTangentMap (f : K ⟶ H) (h : H ⟶ CommHopfAlgCat.of ℝ S) :
    OrbitTangentSpace h →ₗ[ℝ] OrbitTangentSpace (f ≫ h) :=
  Submodule.mapQ _ _ (Derivation.dualCotangentMap f.hom) fun _ hX ↦
    dualCotangentMap_mem_centralizerLieSubalgebra f hX

/-- `orbitTangentMap` sends the class of `X` to the class of its image under the differential. -/
@[simp]
theorem orbitTangentMap_mk (f : K ⟶ H) (h : H ⟶ CommHopfAlgCat.of ℝ S) (X : 𝔤) :
    orbitTangentMap f h (Submodule.Quotient.mk X) =
      Submodule.Quotient.mk (Derivation.dualCotangentMap f.hom X) := by
  rw [orbitTangentMap, Submodule.mapQ_apply]

/-- A schematically dominant homomorphism, that is, one with injective coordinate map, induces a
surjection on tangent spaces. -/
theorem orbitTangentMap_surjective_of_injective (f : K ⟶ H) (hf : Function.Injective f.hom)
    (h : H ⟶ CommHopfAlgCat.of ℝ S) : Function.Surjective (orbitTangentMap f h) := fun y ↦ by
  induction y using Submodule.Quotient.induction_on with
  | _ Y =>
    obtain ⟨X, rfl⟩ := f.dualCotangentMap_surjective_of_injective hf Y
    exact ⟨Submodule.Quotient.mk X, orbitTangentMap_mk f h X⟩

/-- The map of tangent spaces induced by a group homomorphism is complex linear. -/
theorem HasShimuraAdjointHodgeTypes.isComplexLinearMap_orbitTangentMap (f : K ⟶ H)
    {h : H ⟶ CommHopfAlgCat.of ℝ S} (hh : HasShimuraAdjointHodgeTypes h)
    (hfh : HasShimuraAdjointHodgeTypes (f ≫ h)) :
    IsComplexLinearMap hh.complexStructure hfh.complexStructure (orbitTangentMap f h) := by
  rw [isComplexLinearMap_iff_apply]
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ X => simp [dualCotangentMap_adjointRealAction]

end Functoriality

section Conjugation

variable (g : HopfAlgebra.points (H := H) (CommAlgCat.of ℝ ℝ)) (h : H ⟶ CommHopfAlgCat.of ℝ S)

/-- The isomorphism from the tangent space at `h` to the one at its conjugate by `g ∈ G(ℝ)`,
induced by `Ad g`. -/
noncomputable def orbitTangentConjEquiv :
    OrbitTangentSpace h ≃ₗ[ℝ] OrbitTangentSpace ((H.innerConjugationIso g).hom ≫ h) :=
  Submodule.Quotient.equiv _ _ (Derivation.basePointsAdjointLieEquiv g).toLinearEquiv
    (congrArg LieSubalgebra.toSubmodule (map_centralizerLieSubalgebra_innerConjugationIso g h))

/-- `orbitTangentConjEquiv` sends the class of `X` to the class of `Ad g X`. -/
@[simp]
theorem orbitTangentConjEquiv_mk (X : 𝔤) :
    orbitTangentConjEquiv g h (Submodule.Quotient.mk X) =
      Submodule.Quotient.mk (Derivation.basePointsAdjointLieEquiv g X) :=
  (rfl)

variable {h}

/-- The complex structures on the tangent spaces are invariant under conjugation by `G(ℝ)`. -/
theorem HasShimuraAdjointHodgeTypes.isComplexLinearMap_orbitTangentConjEquiv
    (hh : HasShimuraAdjointHodgeTypes h) :
    IsComplexLinearMap hh.complexStructure
      ((HasShimuraAdjointHodgeTypes.innerConjugationIso_iff g).2 hh).complexStructure
      (orbitTangentConjEquiv g h).toLinearMap := by
  rw [isComplexLinearMap_iff_apply]
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ X =>
    simp only [LinearEquiv.coe_toLinearMap, complexStructure_mk, orbitTangentConjEquiv_mk,
      basePointsAdjointLieEquiv_adjointRealAction]

end Conjugation

end TauCeti.DeligneTorus
