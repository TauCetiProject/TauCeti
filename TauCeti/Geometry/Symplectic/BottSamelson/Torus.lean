/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.AngleTorus
public import TauCeti.Geometry.Symplectic.BottSamelson.Restriction
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Torus
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization.Unitary
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict

/-!
# The torus action on the word `121` Bott–Samelson variety and its moment map

The Bott–Samelson variety of the word `121`,

`X = {(L₁, P, L) | L₁ ⊆ P₀, L₁ ⊆ P, L ⊆ P}`,

with `L₁, L` lines and `P` a plane of `ℂ³` and `P₀ = span(e₀, e₁)`, is the set of triples
`([v₁], [m], [v])` of points of `ℂP²` with `v₁ 2 = 0`, `m ⬝ v₁ = 0` and `m ⬝ v = 0`, the plane being
`P = ker m` (`TauCeti.BottSamelson.variety`). It carries the restriction `ω` of the ambient form
`a σ₁ + b σ₂ + c σ₁` (`TauCeti.BottSamelson.varietyForm`), symplectic for positive weights
(`TauCeti.BottSamelson.isSymplectic_varietyForm`).

**The action.** The torus `T = (ℝ / 2πℤ)³` of angles acts on `ℂ³` through the diagonal unitary
matrices `D_θ = diag(e^{iθ₀}, e^{iθ₁}, e^{iθ₂})` (`TauCeti.unitaryAngleTorusHom`), and so on lines
and planes. It preserves `P₀`, so it acts on `X` (`TauCeti.BottSamelson.instMulActionVariety`):

`θ • ([v₁], [m], [v]) = ([D_θ v₁], [D_θ⁻¹ m], [D_θ v])`

(`TauCeti.BottSamelson.coe_smul_variety`), the plane `ker m` going to `D_θ (ker m) = ker (D_θ⁻¹ m)`,
since `D_θ⁻¹ m ⬝ D_θ v = m ⬝ v`. On the flags `(L₁, P, L)` this is the action of the diagonal
unitaries on subspaces. The fixed points and kernel of that action on triples of submodules are
classified in `TauCeti.Geometry.Symplectic.BottSamelson.FixedFlag`; this classification is not yet
transferred to the action on `X` defined here. The action is smooth
(`TauCeti.BottSamelson.instContMDiffSMulVariety`), and the ambient point
`(L₁, P, L) ↦ (L₁, P^⊥, L)` of `TauCeti.Geometry.Symplectic.BottSamelson.Restriction` intertwines it
with the diagonal action of `U(3)` on `CP² × CP² × CP²` through `θ ↦ D_θ`
(`TauCeti.BottSamelson.ambientPoint_coe_smul`).

**The moment map.** With the convention `ι_(ξ_X) ω = d⟨μ, ξ⟩`, the action of `T` is Hamiltonian
with moment map

`μ(L₁, P, L) = a diag(Π_{L₁}) + b diag(Π_P) + c diag(Π_L) ∈ ℝ³`

(`TauCeti.BottSamelson.varietyMoment`), the diagonal of the Hermitian matrix
`H = a Π_{L₁} + b Π_P + c Π_L` of the ambient `U(3)` moment map, read on the Lie algebra `ℝ³` of
`T` by `⟨μ, θ⟩ = ∑ₖ θₖ μₖ` (`TauCeti.BottSamelson.hamiltonianTorusData_varietyForm`): every
element of `T` preserves `ω`, the moment map is `T`-invariant, and for every `θ ∈ ℝ³` the
fundamental vector field of `θ` on `X` is the Hamiltonian vector field of `⟨μ, θ⟩`. For
nonnegative weights its values form exactly the moment hexagon
`TauCeti.BottSamelson.momentPolygon`
(`TauCeti.BottSamelson.range_varietyMoment`).

The proof restricts the coadjoint-equivariant moment map `H` of the diagonal action of `U(3)` on the
ambient space (`TauCeti.BottSamelson.isEquivariantMomentMap_ambientMomentMap`) along the
homomorphism `θ ↦ D_θ`, whose differential is `θ ↦ i diag(θ)`
(`TauCeti.unitaryLieAlgebraEquiv_groupLieAlgebraMap_unitaryAngleTorusHom`), so that the
restricted moment map pairs `θ` with `H` as `-i tr(H i diag(θ)) = ∑ₖ θₖ Hₖₖ`. It then pulls this
moment map back along the equivariant map `X → CP² × CP² × CP²`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback`).

## Main definitions

* `TauCeti.BottSamelson.instMulActionVariety`: the action of `T = (ℝ / 2πℤ)³` on `X`.
* `TauCeti.BottSamelson.varietyMoment`: the moment map `μ = diag(H)`, as a vector of `ℝ³`.
* `TauCeti.BottSamelson.varietyMomentMap`: the same moment map, as a covector on the Lie algebra of
  `T`.

## Main results

* `TauCeti.BottSamelson.instContMDiffSMulVariety`: the action is smooth.
* `TauCeti.BottSamelson.ambientPoint_coe_smul`: the ambient point is equivariant.
* `TauCeti.BottSamelson.hamiltonianTorusData_varietyForm`: the action of `T` on `(X, ω)` is
  Hamiltonian with moment map `μ`.
* `TauCeti.BottSamelson.range_varietyMoment`: for nonnegative weights its image is the moment
  hexagon.

## References

* L. Escobar, *Brick manifolds and toric varieties of brick polytopes*, Electron. J. Combin. 23
  (2016), §3.2 and §4.1 (Bott–Samelson varieties inside products of Grassmannians, and their torus
  actions).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lectures 22 and 27 (moment maps of restricted actions and of torus actions).
-/

public section

noncomputable section

open Matrix Projectivization
open scoped Manifold ContDiff Real LinearAlgebra.Projectivization Matrix.Norms.L2Operator
  ComplexConjugate

namespace TauCeti.BottSamelson

open ComplexProjectiveSpace

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

local instance factTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### The action of the torus -/

/-- The torus `T = (ℝ / 2πℤ)³` preserves the variety: `([D_θ v₁], [D_θ⁻¹ m], [D_θ v])` lies in `X`
whenever `([v₁], [m], [v])` does, for `D_θ = diag(e^{iθₖ})`. -/
theorem smul_mem_variety (θ : Multiplicative (Fin 3 → AddCircle (2 * π)))
    {x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)} (hx : x ∈ variety) :
    (UnitaryGroup.toGL (unitaryAngleTorusHom (Fin 3) θ) • x.1,
      UnitaryGroup.toGL (unitaryAngleTorusHom (Fin 3) θ⁻¹) • x.2.1,
      UnitaryGroup.toGL (unitaryAngleTorusHom (Fin 3) θ) • x.2.2) ∈ variety := by
  obtain ⟨x₁, y, x₃⟩ := x
  induction x₁ with | h v₁ hv₁ => ?_
  induction y with | h m hm => ?_
  induction x₃ with | h v hv => ?_
  rw [mk_mem_variety_iff] at hx
  obtain ⟨h₁, h₂, h₃⟩ := hx
  -- `diag(conj dₖ)` and `diag(dₖ)` for unit complex numbers `dₖ` do not change the pairing.
  have hdot (w : Fin 3 → ℂ) :
      ((diagonal fun k ↦ conj ((θ.toAdd k).toCircle : ℂ)) *ᵥ m) ⬝ᵥ
        ((diagonal fun k ↦ ((θ.toAdd k).toCircle : ℂ)) *ᵥ w) = m ⬝ᵥ w := by
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : conj ((θ.toAdd k).toCircle : ℂ) * (θ.toAdd k).toCircle = 1 := by
      rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
    linear_combination m k * w k * hk
  simp only [Projectivization.smul_mk, mk_mem_variety_iff, UnitaryGroup.toGL_smul]
  rw [coe_unitaryAngleTorusHom_inv, coe_unitaryAngleTorusHom]
  simp only [hdot, mulVec_diagonal, h₁, mul_zero, h₂, h₃, and_self]

/-- The torus `T = (ℝ / 2πℤ)³` acts on the word `121` Bott–Samelson variety: an angle `θ` sends
the flag `([v₁], [m], [v])` to `([D_θ v₁], [D_θ⁻¹ m], [D_θ v])`, for the diagonal unitary matrix
`D_θ = diag(e^{iθₖ})`. -/
instance instSMulVariety : SMul (Multiplicative (Fin 3 → AddCircle (2 * π))) variety where
  smul θ x := ⟨(UnitaryGroup.toGL (unitaryAngleTorusHom (Fin 3) θ) • x.val.1,
    UnitaryGroup.toGL (unitaryAngleTorusHom (Fin 3) θ⁻¹) • x.val.2.1,
    UnitaryGroup.toGL (unitaryAngleTorusHom (Fin 3) θ) • x.val.2.2), smul_mem_variety θ x.property⟩

/-- The torus acts on a flag `([v₁], [m], [v])` of the variety by `([D_θ v₁], [D_θ⁻¹ m], [D_θ v])`,
with `D_θ = diag(e^{iθₖ})` acting through the general linear group. -/
@[simp]
theorem coe_smul_variety (θ : Multiplicative (Fin 3 → AddCircle (2 * π))) (x : variety) :
    ((θ • x : variety) : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) =
      (UnitaryGroup.toGL (unitaryAngleTorusHom (Fin 3) θ) • x.val.1,
        UnitaryGroup.toGL (unitaryAngleTorusHom (Fin 3) θ⁻¹) • x.val.2.1,
        UnitaryGroup.toGL (unitaryAngleTorusHom (Fin 3) θ) • x.val.2.2) :=
  (rfl)

/-- **The torus `T = (ℝ / 2πℤ)³` acts on the word `121` Bott–Samelson variety**, by
`θ • ([v₁], [m], [v]) = ([D_θ v₁], [D_θ⁻¹ m], [D_θ v])` for `D_θ = diag(e^{iθₖ})`. On the flags
`(L₁, P, L)` it acts by `D_θ` on lines and planes, since `D_θ (ker m) = ker (D_θ⁻¹ m)`. -/
instance instMulActionVariety : MulAction (Multiplicative (Fin 3 → AddCircle (2 * π))) variety where
  one_smul x := Subtype.ext <| by
    rw [coe_smul_variety]
    simp only [inv_one, map_one, UnitaryGroup.toGL_one, one_smul]
  mul_smul θ θ' x := Subtype.ext <| by
    rw [coe_smul_variety, coe_smul_variety, coe_smul_variety]
    simp only [mul_inv, map_mul, UnitaryGroup.toGL_mul, mul_smul]

/-- Conjugation of `CP²` intertwines `D_θ⁻¹` with `D_θ`: the class of `conj (D_θ⁻¹ m)` is that of
`D_θ (conj m)`, since `D_θ⁻¹ = conj D_θ`. On the plane factor of the ambient point, this says that
the line orthogonal to `ker (D_θ⁻¹ m)` is `D_θ` applied to the line orthogonal to `ker m`. -/
private theorem conjugation_unitaryAngleTorusHom_inv_smul
    (θ : Multiplicative (Fin 3 → AddCircle (2 * π))) (p : ComplexProjectiveSpace 2) :
    conjugation 2 (unitaryAngleTorusHom (Fin 3) θ⁻¹ • p) =
      unitaryAngleTorusHom (Fin 3) θ • conjugation 2 p := by
  obtain ⟨y, rfl⟩ := (homeomorphProjectivization 2).symm.surjective p
  induction y with | h m hm => ?_
  -- Pass to homogeneous coordinates, where both sides are classes of vectors.
  rw [← homeomorphProjectivization_symm_toGL_smul, Projectivization.smul_mk,
    conjugation_homeomorphProjectivization_symm_mk, conjugation_homeomorphProjectivization_symm_mk,
    ← homeomorphProjectivization_symm_toGL_smul, Projectivization.smul_mk]
  -- The vectors `conj (D_θ⁻¹ m)` and `D_θ (conj m)` agree entrywise.
  congr 2
  rw [UnitaryGroup.toGL_smul, UnitaryGroup.toGL_smul, coe_unitaryAngleTorusHom_inv,
    coe_unitaryAngleTorusHom]
  funext k
  simp [mulVec_diagonal]

/-- **The ambient point is equivariant.** The map `(L₁, P, L) ↦ (L₁, P^⊥, L)` from `X` to
`CP² × CP² × CP²` sends `θ • x` to the image of the ambient point of `x` under the diagonal
action of the unitary matrix `D_θ = diag(e^{iθₖ})`. On the plane factor, `ker (D_θ⁻¹ m)` has
orthogonal line spanned by `conj (D_θ⁻¹ m) = D_θ (conj m)`. -/
theorem ambientPoint_coe_smul (θ : Multiplicative (Fin 3 → AddCircle (2 * π))) (x : variety) :
    ambientPoint (θ • x : variety) = unitaryAngleTorusHom (Fin 3) θ • ambientPoint x := by
  obtain ⟨⟨x₁, y, x₃⟩, hx⟩ := x
  rw [coe_smul_variety]
  simp only [ambientPoint_apply, homeomorphProjectivization_symm_toGL_smul, Prod.smul_mk]
  rw [conjugation_unitaryAngleTorusHom_inv_smul]

/-- **The torus action on the variety is smooth.** -/
instance instContMDiffSMulVariety :
    ContMDiffSMul (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) 𝓘(ℝ, Fin 3 → ℂ) ∞
      (Multiplicative (Fin 3 → AddCircle (2 * π))) variety where
  contMDiff_smul := by
    have hval := (isSmoothEmbedding_subtypeVal_variety_real ∞).contMDiff
    rw [(isSmoothEmbedding_subtypeVal_variety_real ∞).contMDiff_iff_comp]
    -- Through the ambient point, the action is that of the diagonal unitary matrices.
    have h : ContMDiff ((ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)).prod 𝓘(ℝ, Fin 3 → ℂ))
        (𝓘(ℝ, Fin 2 → ℂ).prod (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ))) ∞
        fun p : Multiplicative (Fin 3 → AddCircle (2 * π)) × variety ↦
          unitaryAngleTorusHom (Fin 3) p.1 • ambientPoint (p.2 : ℙ ℂ (Fin 3 → ℂ) ×
            ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) :=
      (contMDiff_unitaryAngleTorusHom.comp contMDiff_fst).smul
        ((contMDiff_ambientPoint.comp hval).comp contMDiff_snd)
    refine (contMDiff_ambientPointInv.comp h).congr fun p ↦ ?_
    rw [Function.comp_apply, Function.comp_apply, ← ambientPoint_coe_smul,
      ambientPointInv_ambientPoint]

/-! ### The moment map -/

variable (a b c : ℝ)

/-- The **moment map of the torus action** on the word `121` Bott–Samelson variety, as a vector of
`ℝ³`: the weighted projector diagonal `μ = a diag(Π_{L₁}) + b diag(Π_P) + c diag(Π_L)`
(`TauCeti.BottSamelson.moment`) of the flag `(L₁, P, L)`, the diagonal of the Hermitian matrix
`a Π_{L₁} + b Π_P + c Π_L`. The subspaces are read through the ambient point `(L₁, P^⊥, L)`. -/
def varietyMoment (x : variety) : Fin 3 → ℝ :=
  moment a b c (homeomorphFiniteGrassmannian 2 (ambientPoint x).1).toEuclidean
    (homeomorphFiniteGrassmannian 2 (ambientPoint x).2.1).toEuclideanᗮ
    (homeomorphFiniteGrassmannian 2 (ambientPoint x).2.2).toEuclidean

theorem varietyMoment_def (x : variety) :
    varietyMoment a b c x =
      moment a b c (homeomorphFiniteGrassmannian 2 (ambientPoint x).1).toEuclidean
        (homeomorphFiniteGrassmannian 2 (ambientPoint x).2.1).toEuclideanᗮ
        (homeomorphFiniteGrassmannian 2 (ambientPoint x).2.2).toEuclidean :=
  (rfl)

/-- The **moment map of the torus action** on the word `121` Bott–Samelson variety, as a covector
on the Lie algebra `ℝ³` of `T = (ℝ / 2πℤ)³`: at the flag `x`, the covector `θ ↦ ∑ₖ θₖ μₖ` of the
vector `μ = TauCeti.BottSamelson.varietyMoment a b c x`. -/
def varietyMomentMap (x : variety) :
    Module.Dual ℝ (GroupLieAlgebra (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
      (Multiplicative (Fin 3 → AddCircle (2 * π)))) :=
  Fintype.linearCombination ℝ (varietyMoment a b c x)

/-- The moment map pairs `θ ∈ ℝ³` with the flag `x` as `∑ₖ θₖ μₖ`, for
`μ = a diag(Π_{L₁}) + b diag(Π_P) + c diag(Π_L)`. -/
@[simp]
theorem varietyMomentMap_apply (x : variety) (θ : Fin 3 → ℝ) :
    varietyMomentMap a b c x θ = ∑ k, θ k * varietyMoment a b c x k := by
  -- Read `θ` in the model space `ℝ³` of the Lie algebra, where `Fintype.linearCombination` acts.
  change Fintype.linearCombination ℝ (varietyMoment a b c x) θ = _
  simp only [Fintype.linearCombination_apply, smul_eq_mul]

/-- **The torus action on the word `121` Bott–Samelson variety is Hamiltonian.** The torus
`T = (ℝ / 2πℤ)³` acts on `X` by symplectomorphisms of the restriction `ω` of `a σ₁ + b σ₂ + c σ₁`,
with the invariant moment map `μ = a diag(Π_{L₁}) + b diag(Π_P) + c diag(Π_L)`: for every
`θ ∈ ℝ³`, the fundamental vector field `θ_X` satisfies `ι_(θ_X) ω = d⟨μ, θ⟩`. -/
theorem hamiltonianTorusData_varietyForm :
    (varietyForm a b c).HamiltonianTorusData (varietyMomentMap a b c) := by
  set φ := unitaryAngleTorusHom (Fin 3)
  -- The torus acts on the ambient space through `θ ↦ D_θ`.
  let _ : MulAction (Multiplicative (Fin 3 → AddCircle (2 * π))) (ComplexProjectiveSpace 2) :=
    MulAction.compHom _ φ
  have : ContMDiffSMul (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) 𝓘(ℝ, Fin 2 → ℂ) ∞
      (Multiplicative (Fin 3 → AddCircle (2 * π))) (ComplexProjectiveSpace 2) :=
    MulAction.contMDiffSMul_compHom contMDiff_unitaryAngleTorusHom
  have hφ : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
      (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ)) φ 1 :=
    contMDiff_unitaryAngleTorusHom.mdifferentiableAt (by simp)
  -- On the ambient space, `θ` acts factorwise through `MulAction.compHom`, that is, as `D_θ`.
  have hsmul (θ : Multiplicative (Fin 3 → AddCircle (2 * π)))
      (y : ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2 × ComplexProjectiveSpace 2) :
      θ • y = φ θ • y := by
    obtain ⟨y₁, y₂, y₃⟩ := y
    simp only [Prod.smul_mk, MulAction.compHom_smul_def]
  have hf : ContMDiff 𝓘(ℝ, Fin 3 → ℂ)
      (𝓘(ℝ, Fin 2 → ℂ).prod (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ))) ∞
      (ambientPoint ∘ Subtype.val : variety → _) :=
    contMDiff_ambientPoint.comp (isSmoothEmbedding_subtypeVal_variety_real ∞).contMDiff
  -- Restrict the moment map of `U(3)` to `T`, then pull it back to `X`.
  have hX := ((isEquivariantMomentMap_ambientMomentMap a b c).comp_monoidHom φ hφ
    hsmul).mpullback hf fun θ x ↦ (ambientPoint_coe_smul θ x).trans (hsmul θ _).symm
  -- The restricted moment map is the diagonal of `H`, since `dφ θ = i diag(θ)`.
  have hμ : (fun x : variety ↦ (ambientMomentMap a b c (ambientPoint x)).comp
      (φ.groupLieAlgebraMap (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
        (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))).toLinearMap) = varietyMomentMap a b c := by
    funext x
    refine LinearMap.ext fun (θ : Fin 3 → ℝ) ↦ ?_
    have hdφ := unitaryLieAlgebraEquiv_groupLieAlgebraMap_unitaryAngleTorusHom (ι := Fin 3) θ
    refine Eq.trans ?_ (varietyMomentMap_apply a b c x θ).symm
    rw [varietyMoment_def, ← unitaryTorusRestriction_ambientMomentMap,
      ← apply_unitaryTorusLieMap, ← hdφ]
    exact congrArg (ambientMomentMap a b c (ambientPoint x))
      ((unitaryLieAlgebraEquiv (Fin 3)).symm_apply_apply _).symm
  refine ⟨?_, fun θ ↦ ?_⟩
  · rw [varietyForm_def, ← hμ]
    exact hX
  -- Each `θ` acts by a symplectomorphism, since `D_θ` preserves the ambient form.
  rw [varietyForm_def, SmoothForm.mpullback_mpullback_of_comp_eq _ hf hf
      (contMDiff_const_smul (φ θ)) (funext fun x ↦ ambientPoint_coe_smul θ x),
    mpullback_smul_ambientForm]

/-- **The moment image of the word `121` Bott–Samelson variety is the hexagon.** For nonnegative
weights, the values of the moment map `μ = a diag(Π_{L₁}) + b diag(Π_P) + c diag(Π_L)` of the
torus action form exactly the hexagon `TauCeti.BottSamelson.momentPolygon`. -/
theorem range_varietyMoment {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Set.range (varietyMoment a b c) = momentPolygon a b c := by
  rw [← moment_ambientPoint_range ha hb hc]
  ext μ
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, x.property, hx⟩, fun ⟨x, hx, hμ⟩ ↦ ⟨⟨x, hx⟩, hμ⟩⟩

end TauCeti.BottSamelson
