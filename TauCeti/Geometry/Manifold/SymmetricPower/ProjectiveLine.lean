/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Analysis.Polynomial.SymmetricPower.ProjectiveLine
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Geometry.Manifold.SymmetricPower
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization
import TauCeti.Geometry.Manifold.Projectivization.Map
import TauCeti.Geometry.Manifold.SymmetricPower.Manifold

/-!
# The symmetric power of the Riemann sphere is biholomorphic to complex projective space

The binary form `Sym.binaryForm` sends an unordered `n`-tuple of points `[vᵢ₀ : vᵢ₁]` of the
projective line to the point of `ℂPⁿ` whose homogeneous coordinates are the coefficients of
`∏ᵢ (vᵢ₁ X - vᵢ₀ Y)`, and it is a homeomorphism `Sym ℂP¹ n ≃ₜ ℂPⁿ`
(`Sym.binaryFormHomeomorph`). This file shows that it is a biholomorphism
(`Sym.binaryFormDiffeomorph`) when the symmetric power of the Riemann sphere `OnePoint ℂ` carries
its complex structure as the symmetric power of a complex curve, the elementary-symmetric charted
structure `TauCeti.symChartedSpace`, and `ℂPⁿ` carries its standard affine charts.

The proof uses one chart of `Sym (OnePoint ℂ) n` for every point `a` of the plane. The Möbius
transformation `z ↦ 1 / (z - a)` is a holomorphic coordinate on the Riemann sphere minus `a`; on
the unordered tuples avoiding `a`, the elementary symmetric functions of these coordinates form a
chart of the maximal atlas, a single coordinate patch in the sense of `symOpenPartialHomeomorph`.
In this chart the binary form is affine: the Möbius transformation acts on binary forms by the
linear substitution `F(X, Y) ↦ F(a X + Y, X)` (`TauCeti.binaryFormCoeff_invSub`), and on tuples of
finite points the binary form is the elementary symmetric chart followed by the inverse of the
affine chart of `ℂPⁿ` at the top coordinate (`Sym.binaryForm_map_eq_affineChart_symm_coeffEquiv`).
Every unordered tuple avoids some point of the plane, so these charts cover the symmetric power.

This is the genus-zero case of the complex structure on the symmetric products `Sym^g(Σ)` of
Heegaard Floer homology: for a sphere with `b` basepoints the relevant symmetric product is
`Sym^(b-1)(S²) ≅ ℂP^(b-1)`.

## Main declarations

* `Sym.binaryFormDiffeomorph`: the biholomorphism `Sym (OnePoint ℂ) n ≃ ℂPⁿ` given by the binary
  form.

## References

* I. G. Macdonald, *Symmetric products of an algebraic curve*, Topology **1** (1962), 319–343.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. 159 (2004), 1027–1158, §2.2.
-/

public section

open Matrix Polynomial Projectivization Topology TauCeti
open scoped Manifold ContDiff LinearAlgebra.Projectivization OnePoint

namespace Sym

variable {n : ℕ}

/-! ### The Möbius coordinate `z ↦ 1 / (z - a)` -/

/-- The Möbius transformation `z ↦ 1 / (z - a)`, sending `a` to `∞` and `∞` to `0`. -/
private noncomputable def invSubGL (a : ℂ) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, -a] (by simp [det_fin_two])

private theorem invSubGL_smul_eq_infty_iff (a : ℂ) (x : OnePoint ℂ) :
    invSubGL a • x = (∞ : OnePoint ℂ) ↔ x = a := by
  induction x using OnePoint.rec with
  | infty => simp [OnePoint.smul_infty_eq_ite, invSubGL, GeneralLinearGroup.mkOfDetNeZero]
  | coe z =>
    simp [OnePoint.smul_some_eq_ite, invSubGL, GeneralLinearGroup.mkOfDetNeZero, sub_eq_zero,
      ← sub_eq_add_neg]

private theorem invSub_vec_ne_zero (a : ℂ) {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    ![v 1, v 0 - a * v 1] ≠ 0 := by
  intro h
  have h1 : v 1 = 0 := by simpa using congrFun h 0
  have h0 : v 0 = 0 := by simpa [h1] using congrFun h 1
  exact hv (funext fun i => by fin_cases i <;> simp [h0, h1])

/-- In homogeneous coordinates the Möbius transformation `z ↦ 1 / (z - a)` sends `[v₀ : v₁]` to
`[v₁ : v₀ - a v₁]`. -/
private theorem equivProjectivization_invSubGL_smul (a : ℂ) {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    OnePoint.equivProjectivization ℂ
        (invSubGL a • (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk ℂ v hv)) =
      Projectivization.mk ℂ ![v 1, v 0 - a * v 1] (invSub_vec_ne_zero a hv) := by
  rw [OnePoint.equivProjectivization_smul, Equiv.apply_symm_apply, smul_mk]
  congr 1
  funext i
  fin_cases i <;>
    simp [invSubGL, GeneralLinearGroup.mkOfDetNeZero, Units.smul_def, mulVec, dotProduct,
      Fin.sum_univ_two, sub_eq_add_neg, mul_comm]

/-- The holomorphic coordinate `z ↦ 1 / (z - a)` of the Riemann sphere minus `a`. -/
private noncomputable def invSubChart (a : ℂ) : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  (Diffeomorph.constSmul 𝓘(ℂ) ω (invSubGL a)).toHomeomorph.toOpenPartialHomeomorph.trans
    OnePoint.affineChart

private theorem invSubChart_apply (a : ℂ) (x : OnePoint ℂ) :
    invSubChart a x = OnePoint.affineChart (invSubGL a • x) := by
  simp [invSubChart]

private theorem mem_invSubChart_source {a : ℂ} {x : OnePoint ℂ} :
    x ∈ (invSubChart a).source ↔ x ≠ a := by
  simp [invSubChart, invSubGL_smul_eq_infty_iff]

private theorem invSubChart_mem_maximalAtlas (a : ℂ) :
    invSubChart a ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) :=
  (Diffeomorph.constSmul 𝓘(ℂ) ω (invSubGL a)).trans_mem_maximalAtlas le_top
    OnePoint.affineChart_mem_maximalAtlas

/-- Away from `a`, the coordinate `z ↦ 1 / (z - a)` is the Möbius transformation itself. -/
private theorem coe_invSubChart {a : ℂ} {x : OnePoint ℂ} (hx : x ≠ a) :
    ((invSubChart a x : ℂ) : OnePoint ℂ) = invSubGL a • x := by
  rw [invSubChart_apply]
  exact OnePoint.coe_affineChart_of_ne_infty ((invSubGL_smul_eq_infty_iff a x).not.2 hx)

/-! ### The chart of the symmetric power on the tuples avoiding a point -/

/-- The elementary symmetric functions of the coordinates `1 / (z - a)` of the points of an
unordered tuple avoiding `a`: an elementary-symmetric chart with a single coordinate patch. -/
private noncomputable def symInvSubChart (a : ℂ) :
    OpenPartialHomeomorph (Sym (OnePoint ℂ) n) (Fin n → ℂ) :=
  symOpenPartialHomeomorph (fun _ : Unit => invSubChart a) (fun _ => (invSubChart a).source)
    (fun _ => n) (by simp) (fun _ => (invSubChart a).open_source) (fun _ => subset_rfl)
    Subsingleton.pairwise (Equiv.uniqueSigma fun _ => Fin n)
    ⟨fun _ => Sym.replicate n ⟨∞, mem_invSubChart_source.2 (OnePoint.infty_ne_coe a)⟩⟩

private theorem symInvSubChart_mem_maximalAtlas (a : ℂ) :
    letI := symChartedSpace (K := ℂ) (α := OnePoint ℂ) (n := n)
    symInvSubChart (n := n) a ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ω (Sym (OnePoint ℂ) n) :=
  symOpenPartialHomeomorph_mem_maximalAtlas _ _ _ _ _ _ _ _ _
    fun _ => invSubChart_mem_maximalAtlas a

/-- A tuple avoiding `a` is the concatenation of the single tuple of points of the Riemann sphere
minus `a` that it defines. -/
private theorem sumSubtype_attach {a : ℂ} {t : Sym (OnePoint ℂ) n} (ht : (a : OnePoint ℂ) ∉ t) :
    sumSubtype (fun _ : Unit => (invSubChart a).source) (fun _ => n) (by simp)
      (fun _ => t.attach.map fun x =>
        ⟨x.val, mem_invSubChart_source.2 fun h => ht (h ▸ x.property)⟩) = t := by
  apply Sym.coe_injective
  rw [coe_sumSubtype, Finset.univ_unique, Finset.sum_singleton, ← Sym.coe_map, Sym.map_map]
  exact congrArg _ (attach_map_coe t)

private theorem mem_symInvSubChart_source {a : ℂ} {t : Sym (OnePoint ℂ) n} :
    t ∈ (symInvSubChart a).source ↔ (a : OnePoint ℂ) ∉ t := by
  rw [symInvSubChart, symOpenPartialHomeomorph_source]
  refine ⟨?_, fun ht => ⟨_, sumSubtype_attach ht⟩⟩
  rintro ⟨p, rfl⟩ ha
  obtain ⟨-, hi⟩ := exists_mem_of_mem_sumSubtype ha
  exact mem_invSubChart_source.1 hi rfl

private theorem symInvSubChart_apply {a : ℂ} {t : Sym (OnePoint ℂ) n}
    (ht : (a : OnePoint ℂ) ∉ t) :
    symInvSubChart a t = coeffEquiv ℂ n (t.map (invSubChart a)) := by
  conv_lhs => rw [← sumSubtype_attach ht, symInvSubChart, symOpenPartialHomeomorph_apply]
  ext j
  rw [piSigmaConstHomeomorph_apply, Equiv.uniqueSigma_symm_apply, Sym.map_map]
  conv_rhs => rw [← attach_map_coe t, Sym.map_map]
  rfl

/-! ### The binary form in the Möbius charts -/

/-- The binary form of an unordered tuple of points of the Riemann sphere. -/
private noncomputable def onePointBinaryForm : Sym (OnePoint ℂ) n ≃ₜ ℙ ℂ (Fin (n + 1) → ℂ) :=
  (Homeomorph.mk (equivCongr (OnePoint.equivProjectivization ℂ))
    (continuous_map OnePoint.continuous_equivProjectivization)
    (continuous_map OnePoint.continuous_equivProjectivization_symm)).trans binaryFormHomeomorph

private theorem onePointBinaryForm_apply (t : Sym (OnePoint ℂ) n) :
    onePointBinaryForm t = binaryForm (t.map (OnePoint.equivProjectivization ℂ)) := by
  simp [onePointBinaryForm, equivCongr]

/-- The substitution `F(X, Y) ↦ F(a X + Y, X)` of binary forms, as a linear automorphism. -/
private noncomputable def binaryFormSubstEquiv (a : ℂ) :
    (Fin (n + 1) → ℂ) ≃ₗ[ℂ] Fin (n + 1) → ℂ :=
  LinearEquiv.ofInjectiveEndo (binaryFormSubst a) (binaryFormSubst_injective a)

/-- **The binary form is equivariant for `z ↦ 1 / (z - a)`.** Moving every point of a tuple by the
Möbius transformation moves its binary form by the substitution `F(X, Y) ↦ F(a X + Y, X)`. -/
private theorem binaryForm_map_invSubGL_smul (a : ℂ) (t : Sym (OnePoint ℂ) n) :
    binaryForm ((t.map (invSubGL a • ·)).map (OnePoint.equivProjectivization ℂ)) =
      mapDiffeomorph (binaryFormSubstEquiv a) ω (onePointBinaryForm t) := by
  obtain ⟨p, rfl⟩ := ofFn_surjective t
  set w : Fin n → Fin 2 → ℂ := fun i => (OnePoint.equivProjectivization ℂ (p i)).rep
  have hw (i : Fin n) : w i ≠ 0 := rep_ne_zero _
  have hp (i : Fin n) :
      p i = (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk ℂ (w i) (hw i)) := by
    simp [w, mk_rep]
  have hmap : (ofFn p).map (OnePoint.equivProjectivization ℂ) =
      ofFn fun i => Projectivization.mk ℂ (w i) (hw i) := by
    simp only [map_ofFn, Function.comp_def, w, mk_rep]
  have hmap' : ((ofFn p).map (invSubGL a • ·)).map (OnePoint.equivProjectivization ℂ) =
      ofFn fun i =>
        Projectivization.mk ℂ ![w i 1, w i 0 - a * w i 1] (invSub_vec_ne_zero a (hw i)) := by
    simp only [map_ofFn, Function.comp_def]
    congr 1
    funext i
    conv_lhs => rw [hp i]
    exact equivProjectivization_invSubGL_smul a (hw i)
  rw [onePointBinaryForm_apply, hmap, hmap', binaryForm_ofFn_mk, binaryForm_ofFn_mk,
    coe_mapDiffeomorph, Projectivization.map_mk]
  refine (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(-1) ^ n, ?_⟩
  rw [binaryFormCoeff_invSub, binaryFormSubstEquiv, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_ofInjectiveEndo]

/-- **The binary form in a Möbius chart.** On the unordered tuples avoiding `a`, the binary form
followed by the substitution `F(X, Y) ↦ F(a X + Y, X)` is the inverse of the affine chart of `ℂPⁿ`
at the top coordinate, applied to the elementary symmetric functions of the coordinates
`1 / (z - a)` of the points. -/
private theorem mapDiffeomorph_onePointBinaryForm {a : ℂ} {t : Sym (OnePoint ℂ) n}
    (ht : (a : OnePoint ℂ) ∉ t) :
    mapDiffeomorph (binaryFormSubstEquiv a) ω (onePointBinaryForm t) =
      (affineChart (Fin.last n)).symm (symInvSubChart a t) := by
  classical
  rw [← binaryForm_map_invSubGL_smul, symInvSubChart_apply ht,
    ← binaryForm_map_eq_affineChart_symm_coeffEquiv, map_map, map_map]
  refine congrArg binaryForm (map_congr rfl fun x hx => ?_)
  simp only [Function.comp_apply]
  rw [coe_invSubChart fun h => ht (h ▸ hx)]

/-- Every unordered tuple of points of the Riemann sphere avoids some point of the plane. -/
private theorem exists_coe_notMem (t : Sym (OnePoint ℂ) n) : ∃ a : ℂ, (a : OnePoint ℂ) ∉ t := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
    (((t : Multiset (OnePoint ℂ)).toFinset).preimage ((↑) : ℂ → OnePoint ℂ)
      OnePoint.coe_injective.injOn)
  exact ⟨a, fun h => ha (by simpa using h)⟩

/-! ### The biholomorphism -/

private theorem contMDiff_onePointBinaryForm :
    letI := symChartedSpace (K := ℂ) (α := OnePoint ℂ) (n := n)
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (onePointBinaryForm (n := n)) := by
  let := symChartedSpace (K := ℂ) (α := OnePoint ℂ) (n := n)
  have := isManifold_symChartedSpace (α := OnePoint ℂ) (n := n)
  intro t
  obtain ⟨a, ha⟩ := exists_coe_notMem t
  have hΦ : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (fun c => (mapDiffeomorph (binaryFormSubstEquiv a) ω).symm
        ((affineChart (K := ℂ) (Fin.last n)).symm c)) :=
    (mapDiffeomorph (binaryFormSubstEquiv a) ω).symm.contMDiff.comp
      (contMDiff_affineChart_symm _ ω)
  refine ((hΦ.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas
    (symInvSubChart_mem_maximalAtlas a))).congr fun s hs => ?_).contMDiffAt
    ((symInvSubChart a).open_source.mem_nhds (mem_symInvSubChart_source.2 ha))
  rw [Function.comp_apply, ← mapDiffeomorph_onePointBinaryForm (mem_symInvSubChart_source.1 hs),
    Diffeomorph.symm_apply_apply]

private theorem contMDiff_onePointBinaryForm_symm :
    letI := symChartedSpace (K := ℂ) (α := OnePoint ℂ) (n := n)
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (onePointBinaryForm (n := n)).symm := by
  let := symChartedSpace (K := ℂ) (α := OnePoint ℂ) (n := n)
  have := isManifold_symChartedSpace (α := OnePoint ℂ) (n := n)
  intro P
  obtain ⟨a, ha⟩ := exists_coe_notMem (onePointBinaryForm.symm P)
  have ha' := mem_symInvSubChart_source.2 ha
  set κ := symInvSubChart (n := n) a
  set D := mapDiffeomorph (binaryFormSubstEquiv (n := n) a) ω
  -- on the tuples avoiding `a`, the affine chart of `D` reads off the chart `κ`
  have hκD (Q : ℙ ℂ (Fin (n + 1) → ℂ)) (hQ : onePointBinaryForm.symm Q ∈ κ.source) :
      affineChart (Fin.last n) (D Q) = κ (onePointBinaryForm.symm Q) := by
    have h := mapDiffeomorph_onePointBinaryForm (mem_symInvSubChart_source.1 hQ)
    rw [Homeomorph.apply_symm_apply] at h
    rw [h, (affineChart (Fin.last n)).right_inv (by simp)]
  have hDP : D P ∈ affineOpen (K := ℂ) (Fin.last n) := by
    have h := mapDiffeomorph_onePointBinaryForm ha
    rw [Homeomorph.apply_symm_apply] at h
    rw [h, ← affineChart_source]
    exact (affineChart (Fin.last n)).map_target (by simp)
  have hκ : affineChart (Fin.last n) (D P) ∈ κ.target := by
    rw [hκD P ha']
    exact κ.map_source ha'
  have hev : (onePointBinaryForm (n := n)).symm =ᶠ[𝓝 P]
      fun Q => κ.symm (affineChart (Fin.last n) (D Q)) := by
    filter_upwards [onePointBinaryForm.symm.continuous.continuousAt.preimage_mem_nhds
      (κ.open_source.mem_nhds ha')] with Q hQ
    rw [hκD Q hQ, κ.left_inv hQ]
  exact (((contMDiffOn_symm_of_mem_maximalAtlas (symInvSubChart_mem_maximalAtlas a)).contMDiffAt
    (κ.open_target.mem_nhds hκ)).comp P (((contMDiffOn_affineChart _ ω).contMDiffAt
      ((isOpen_affineOpen _).mem_nhds hDP)).comp P D.contMDiff.contMDiffAt)).congr_of_eventuallyEq
    hev

/-- **The symmetric power of the Riemann sphere is biholomorphic to complex projective space.**
The binary form, sending an unordered `n`-tuple of points `[vᵢ₀ : vᵢ₁]` of the Riemann sphere to
the point of `ℂPⁿ` with homogeneous coordinates the coefficients of `∏ᵢ (vᵢ₁ X - vᵢ₀ Y)`, is a
biholomorphism from `Sym (OnePoint ℂ) n`, with its elementary-symmetric complex structure
`TauCeti.symChartedSpace`, onto `ℂPⁿ`. Collisions of points, and points at `∞`, are included. -/
noncomputable def binaryFormDiffeomorph :
    letI := symChartedSpace (K := ℂ) (α := OnePoint ℂ) (n := n)
    Sym (OnePoint ℂ) n ≃ₘ^ω⟮𝓘(ℂ, Fin n → ℂ), 𝓘(ℂ, Fin n → ℂ)⟯ ℙ ℂ (Fin (n + 1) → ℂ) :=
  letI := symChartedSpace (K := ℂ) (α := OnePoint ℂ) (n := n)
  { toEquiv := onePointBinaryForm.toEquiv
    contMDiff_toFun := contMDiff_onePointBinaryForm
    contMDiff_invFun := contMDiff_onePointBinaryForm_symm }

/-- The biholomorphism `Sym.binaryFormDiffeomorph` sends a tuple to its binary form. -/
@[simp]
theorem binaryFormDiffeomorph_apply (t : Sym (OnePoint ℂ) n) :
    letI := symChartedSpace (K := ℂ) (α := OnePoint ℂ) (n := n)
    binaryFormDiffeomorph t = binaryForm (t.map (OnePoint.equivProjectivization ℂ)) :=
  onePointBinaryForm_apply t

end Sym
