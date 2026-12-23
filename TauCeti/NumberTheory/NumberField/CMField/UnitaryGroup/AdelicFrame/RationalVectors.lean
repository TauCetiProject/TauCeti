/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.Analysis.HeisenbergModel.SelfDualLattice
public import TauCeti.NumberTheory.NumberField.CMField.HeisenbergDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Subspace
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BorelSpace
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Annihilator
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Instances.Matrix.DenseRange

/-!
# The rational vectors of a hermitian space with an adelic frame

Let `E` be a CM field and `V = (J, x)` a hermitian space with an adelic frame of signs `s` on `ι`
(`TauCeti.FramedHermitianSpace`), so that `x* J x = diag(s)` at the infinite places and
`x* J x = 1` at the finite places. Its **rational vectors** are the lattice
`Λ_V = x⁻¹ E^ι = {(x_∞⁻¹ γ, x_f⁻¹ γ) : γ ∈ E^ι}` in `𝔸^ι = E_∞^ι × 𝔸_f^ι`.

For `t ∈ E` with `conj t = -t` and `t ≠ 0`, `Λ_V` is a self-dual lattice of the adelic Heisenberg
datum `β_s(x, y) = ψ(t · y* ε_s x)` (`TauCeti.HeisenbergDatum.IsSelfDualLattice`), and
`𝔸^ι / Λ_V` is compact. In the frame coordinates `w = x u` of `𝔸^ι` the datum against a rational
vector reads `β_s(u, x⁻¹γ) = ψ(Σ_i t (γ* J)_i w_i)`, because the frame equations turn
`(x⁻¹)* ε_s` into `J x` (`TauCeti.FramedHermitianSpace.star_inv_frame_fst_mul_diagonal`,
`TauCeti.FramedHermitianSpace.star_inv_frame_snd`). So isotropy is the triviality of `ψ` on `E`,
and the separation and injectivity of the characters `u ↦ β_s(x⁻¹γ, u)²` are the facts that `E^ι`
is its own annihilator in `𝔸^ι` and that `ψ` is primitive.

## Main definitions

* `TauCeti.FramedHermitianSpace.rationalVectors`: the lattice `γ ↦ x⁻¹ γ` of rational vectors,
  the preimage of `E^ι` under the frame coordinates `u ↦ x u`
  (`TauCeti.FramedHermitianSpace.frameCoords`).

## Main results

* `TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_rationalVectors`: the adelic datum against a
  rational vector in frame coordinates, and
  `TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_rationalVectors_sq_eq_one_iff`: the kernels of
  the characters `u ↦ β_s(x⁻¹γ, u)²`.
* `TauCeti.FramedHermitianSpace.forall_adelicHeisenbergDatum_sq_eq_one_iff`: for `t ≠ 0`, the
  character `u ↦ β_s(x⁻¹γ, u)²` is trivial on the adelic points of a subspace `Z` exactly when `γ`
  is orthogonal to `Z`.
* `TauCeti.FramedHermitianSpace.isSelfDualLattice_rationalVectors`: `Λ_V` is a self-dual lattice of
  the adelic Heisenberg datum.
* `TauCeti.FramedHermitianSpace.adelicMulVec_map_rationalVectors_standard`: rational matrices
  carry rational vectors of standard spaces to rational vectors.
* `TauCeti.FramedHermitianSpace.rationalVectors_standard_split`: the rational vectors of the
  standard space split coordinatewise.
* `TauCeti.FramedHermitianSpace.rationalVectors_injective`: distinct vectors of `E^ι` have
  distinct rational vectors.
* `TauCeti.FramedHermitianSpace.denseRange_snd_rationalVectors`,
  `TauCeti.FramedHermitianSpace.denseRange_fst_rationalVectors`: the finite parts of the rational
  vectors are dense in `𝔸_fⁿ`, and their infinite parts are dense in `E_∞ⁿ`.
* `TauCeti.FramedHermitianSpace.isClosed_range_rationalVectors`,
  `TauCeti.FramedHermitianSpace.compactSpace_quotient_range_rationalVectors`: `Λ_V` is closed and
  `𝔸^ι / Λ_V` is compact.

## Attribution

Ported from `New.Space.ratVectors`, `New.Space.mem_ratVectors_iff`, the `CompactSpace` instance on
`(n → 𝔸 E) ⧸ V.ratVectors`, `New.Space.beta_vecAtPoint_eq_one` and `New.Space.isDualFamily_beta_sq`
in `src/Lib/Weil/Construction/AdelicRepresentation.lean` (lines 496-590) of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended
from https://github.com/lsernau/grh-lean). There the adeles of `E` are a single ring with an
adelic frame `V.x`; here they are the product `E_∞ × 𝔸_f` of `TauCeti.adelicHeisenbergDatum`, the
frame is the pair of `TauCeti.FramedHermitianSpace`, the datum is that of any nonzero skew-adjoint
`t`, and the fields of `TauCeti.HeisenbergDatum.IsSelfDualLattice` come from
`TauCeti.GlobalNumberFields.forall_adeleAddChar_sum_mul_eq_one_iff`,
`TauCeti.GlobalNumberFields.isPrimitive_adeleAddChar` and
`TauCeti.GlobalNumberFields.finite_setOf_comp_mem_of_isCompact`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField MeasureTheory
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

namespace FramedHermitianSpace

variable {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-! ### Rational vectors -/

/-- The **rational vectors** `Λ_V = x⁻¹ E^ι` of `V`: the map `γ ↦ (x_∞⁻¹ γ, x_f⁻¹ γ)` from `E^ι`
to `𝔸^ι = E_∞^ι × 𝔸_f^ι`. -/
def rationalVectors : (ι → E) →+ (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E]) :=
  V.frameCoords.symm.toAddEquiv.toAddMonoidHom.comp
    ((algebraMap E 𝔸[E]).toAddMonoidHom.compLeft ι)

/-- The rational vector of `γ` is the adelic vector with frame coordinates the diagonal image
of `γ`. -/
theorem rationalVectors_eq_frameCoords_symm (γ : ι → E) :
    V.rationalVectors γ = V.frameCoords.symm (algebraMap E 𝔸[E] ∘ γ) := by
  simp [rationalVectors, Function.comp_def]

/-- The rational vector of `γ` is `(x_∞⁻¹ γ, x_f⁻¹ γ)`. -/
theorem rationalVectors_apply (γ : ι → E) :
    V.rationalVectors γ =
      ((↑V.frame.1⁻¹ : Matrix ι ι _) *ᵥ (algebraMap E (InfiniteAdeleRing E) ∘ γ),
        (↑V.frame.2⁻¹ : Matrix ι ι _) *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ γ)) := by
  simp [rationalVectors_eq_frameCoords_symm, Function.comp_def, AdeleRing.algebraMap_fst_def,
    AdeleRing.algebraMap_snd_def]

/-- The rational vectors of the standard space are the diagonal images
`(γ, γ) ∈ E_∞^ι × 𝔸_f^ι` of the vectors `γ ∈ E^ι`. -/
theorem rationalVectors_standard (γ : ι → E) :
    (FramedHermitianSpace.standard E ι).rationalVectors γ =
      (algebraMap E (InfiniteAdeleRing E) ∘ γ, algebraMap E 𝔸ᶠ[E] ∘ γ) := by
  simp [rationalVectors_apply, frame_standard]

/-- **The rational vectors of the standard space split coordinatewise** along any bijection
`e : ι₁ ⊕ ι₂ ≃ ι`. -/
theorem rationalVectors_standard_split {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] (e : ι₁ ⊕ ι₂ ≃ ι) (p : (ι₁ → E) × (ι₂ → E)) :
    (standard E ι).rationalVectors
        (((Equiv.sumArrowEquivProdArrow ι₁ ι₂ E).symm.trans (Equiv.arrowCongr e (Equiv.refl E)))
          p) =
      adelicSplitEquiv E e
        ((standard E ι₁).rationalVectors p.1, (standard E ι₂).rationalVectors p.2) := by
  rw [adelicSplitEquiv_apply]
  ext i <;>
    · obtain ⟨j, rfl⟩ := e.surjective i
      cases j <;> simp [rationalVectors_standard, Equiv.sumArrowEquivProdArrow]

/-- A rational matrix `M : E^ι → E^κ` carries the rational vectors of the standard space on `ι`
to those of the standard space on `κ`, by `γ ↦ M γ`. -/
theorem adelicMulVec_map_rationalVectors_standard {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ ι E) (γ : ι → E) :
    Prod.adelicMulVec (M.map (algebraMap E (InfiniteAdeleRing E)), M.map (algebraMap E 𝔸ᶠ[E]))
        ((standard E ι).rationalVectors γ) = (standard E κ).rationalVectors (M *ᵥ γ) := by
  rw [rationalVectors_standard, rationalVectors_standard, Prod.adelicMulVec_apply]
  ext i <;> simp [RingHom.map_mulVec]

/-- In frame coordinates, the rational vector of `γ` is the diagonal image of `γ`. -/
@[simp]
theorem frameCoords_rationalVectors (γ : ι → E) :
    V.frameCoords (V.rationalVectors γ) = algebraMap E 𝔸[E] ∘ γ := by
  rw [rationalVectors_eq_frameCoords_symm, ContinuousAddEquiv.apply_symm_apply]

/-- Distinct vectors of `E^ι` have distinct rational vectors. -/
theorem rationalVectors_injective : Function.Injective V.rationalVectors := fun a b h ↦ by
  have h_coords := congrArg V.frameCoords h
  rw [frameCoords_rationalVectors, frameCoords_rationalVectors] at h_coords
  exact (algebraMap E 𝔸[E]).injective.comp_left h_coords

/-- An adelic vector is a rational vector exactly when its frame coordinates are rational. -/
theorem mem_range_rationalVectors_iff (u : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    u ∈ V.rationalVectors.range ↔ ∀ i, V.frameCoords u i ∈ Set.range (algebraMap E 𝔸[E]) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨γ, rfl⟩ i
    exact ⟨γ i, by rw [frameCoords_rationalVectors, Function.comp_apply]⟩
  · choose γ hγ using h
    refine ⟨γ, V.frameCoords.injective ?_⟩
    simpa [funext_iff] using hγ

/-- **The rational vectors are closed** in `𝔸^ι`: they are the vectors whose frame coordinates
lie in the closed subgroup `E` of `𝔸[E]`. -/
instance isClosed_range_rationalVectors :
    IsClosed (V.rationalVectors.range : Set ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E]))) := by
  have h : (V.rationalVectors.range : Set ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E]))) =
      V.frameCoords ⁻¹' Set.univ.pi fun _ ↦ AdeleRing.principalSubgroup (𝓞 E) E := by
    ext u
    rw [SetLike.mem_coe, mem_range_rationalVectors_iff]
    simp [Set.mem_range]
  rw [h]
  exact (isClosed_set_pi fun _ _ ↦ isClosed_principalSubgroup E).preimage (map_continuous _)

/-- The quotient `𝔸^ι / Λ_V` is a Borel space. -/
instance borelSpace_quotient_range_rationalVectors :
    BorelSpace (((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range) :=
  QuotientAddGroup.borelSpace

/-! ### The adelic datum on rational vectors -/

/-- The pairing of `y γ` with `A v` over an `E`-algebra `R`, in the coordinates `x v`: if
`y* A = J x`, then `t · (y γ)* A v = Σ_i t (γ* J)_i (x v)_i`. With `y = x⁻¹` this is the adelic
datum against a rational vector at the infinite places (`A = diag(s)`) and at the finite places
(`A = 1`). -/
private theorem mul_star_mulVec_dotProduct_mulVec {R : Type*} [CommRing R] [StarRing R]
    [Algebra E R] [StarModule E R] {x y A : Matrix ι ι R}
    (h : star y * A = V.gram.map (algebraMap E R) * x) (t : E) (γ : ι → E) (v : ι → R) :
    algebraMap E R t * (star (y *ᵥ (algebraMap E R ∘ γ)) ⬝ᵥ A *ᵥ v) =
      ∑ i, algebraMap E R (t * (star γ ᵥ* V.gram) i) * (x *ᵥ v) i := by
  have h_star : star (algebraMap E R ∘ γ) = algebraMap E R ∘ star γ :=
    funext fun i ↦ (algebraMap_star_comm (γ i)).symm
  have h_vecMul : (algebraMap E R ∘ star γ) ᵥ* V.gram.map (algebraMap E R) =
      algebraMap E R ∘ (star γ ᵥ* V.gram) :=
    funext fun i ↦ ((algebraMap E R).map_vecMul V.gram (star γ) i).symm
  -- Both pairings are `γ* M v` with `M = y* A = J x`.
  have h_pair : star (y *ᵥ (algebraMap E R ∘ γ)) ⬝ᵥ A *ᵥ v =
      (algebraMap E R ∘ (star γ ᵥ* V.gram)) ⬝ᵥ x *ᵥ v := by
    simp only [star_mulVec, dotProduct_mulVec, vecMul_vecMul, h_star, ← h_vecMul, ← h,
      star_eq_conjTranspose]
  rw [h_pair]
  simp only [dotProduct, Finset.mul_sum, map_mul, Function.comp_apply, mul_assoc]

/-- **The adelic datum against a rational vector, in frame coordinates**:
`β_s(u, x⁻¹γ) = ψ(Σ_i t (γ* J)_i (x u)_i)`, where `ψ` is the standard character of the adeles. -/
theorem adelicHeisenbergDatum_rationalVectors (t : E) (ht : t ∈ skewAdjoint E)
    (u : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) (γ : ι → E) :
    adelicHeisenbergDatum ι t ht s u (V.rationalVectors γ) =
      adeleAddChar E (∑ i, algebraMap E 𝔸[E] (t * (star γ ᵥ* V.gram) i) * V.frameCoords u i) := by
  rw [adelicHeisenbergDatum_apply, rationalVectors_apply, AddChar.map_sum_eq_prod]
  simp only [adeleAddChar_algebraMap_mul, Finset.prod_mul_distrib, frameCoords_apply]
  congr 1
  · rw [V.mul_star_mulVec_dotProduct_mulVec V.star_inv_frame_fst_mul_diagonal,
      AddChar.map_sum_eq_prod]
  · rw [← one_mulVec u.2, V.mul_star_mulVec_dotProduct_mulVec
      ((Matrix.mul_one _).trans V.star_inv_frame_snd), AddChar.map_sum_eq_prod, one_mulVec]

/-- The characters of the lattice: `β_s(x⁻¹γ, u)² = 1` exactly when
`ψ(Σ_i 2t (γ* J)_i (x u)_i) = 1`. -/
theorem adelicHeisenbergDatum_rationalVectors_sq_eq_one_iff (t : E) (ht : t ∈ skewAdjoint E)
    (γ : ι → E) (u : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum ι t ht s (V.rationalVectors γ) u ^ 2 = 1 ↔
      adeleAddChar E (∑ i, algebraMap E 𝔸[E] (2 * t * (star γ ᵥ* V.gram) i) *
        V.frameCoords u i) = 1 := by
  set β := adelicHeisenbergDatum ι t ht s
  -- `β (x⁻¹γ) u` is the inverse of `β u (x⁻¹γ)`, whose square is the character in question.
  have h_swap : β (V.rationalVectors γ) u ^ 2 * β u (V.rationalVectors γ) ^ 2 = 1 := by
    rw [← mul_pow, β.apply_mul_apply_swap, one_pow]
  have h_sq : β u (V.rationalVectors γ) ^ 2 = adeleAddChar E
      (∑ i, algebraMap E 𝔸[E] (2 * t * (star γ ᵥ* V.gram) i) * V.frameCoords u i) := by
    rw [adelicHeisenbergDatum_rationalVectors, sq, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
      ← Finset.sum_add_distrib]
    simp only [← add_mul, ← map_add, two_mul]
  rw [← Circle.coe_eq_one, ← h_sq]
  constructor <;> intro h
  · simpa [h] using h_swap
  · simpa [h] using h_swap

/-- For a nonzero skew-adjoint `t`, a rational vector `γ` is orthogonal to a subspace `Z` exactly
when `β_s(x⁻¹ γ, x⁻¹ a)² = 1` for every adelic point `a` of `Z`. For `t = 0` the datum is trivial,
so the equivalence fails. -/
theorem forall_adelicHeisenbergDatum_sq_eq_one_iff (t : E) (ht : t ∈ skewAdjoint E) (ht₀ : t ≠ 0)
    {Z : Submodule E (ι → E)} {γ : ι → E} :
    (∀ a : Z.adelicPoints, adelicHeisenbergDatum ι t ht s (V.rationalVectors γ)
      (V.adelicPointsFrameCoords Z a) ^ 2 = 1) ↔ ∀ z ∈ Z, V.gramForm γ z = 0 := by
  simp only [adelicPointsFrameCoords_apply, adelicHeisenbergDatum_rationalVectors_sq_eq_one_iff,
    ContinuousAddEquiv.apply_symm_apply]
  have hz (z : ι → E) : V.gramForm γ z = ∑ i, (star γ ᵥ* V.gram) i * z i := by
    rw [gramForm_apply, dotProduct_mulVec, dotProduct]
  constructor
  · intro h z hzZ
    by_contra hne
    -- The character `c ↦ ψ(2t (γ* J z) c)` of `𝔸` would be trivial.
    refine isPrimitive_adeleAddChar (K := E) (a := algebraMap E 𝔸[E] (2 * t * V.gramForm γ z))
      ((map_ne_zero _).2 (mul_ne_zero (mul_ne_zero two_ne_zero ht₀) hne)) ?_
    ext c
    have := h ⟨c • fun i ↦ algebraMap E 𝔸[E] (z i),
      Z.adelicPoints.smul_mem c (Submodule.algebraMap_comp_mem_adelicPoints hzZ)⟩
    rw [AddChar.mulShift_apply, one_apply, ← this, hz]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
    congr 3 with i
    ring
  · rintro h ⟨a, ha⟩
    let ℓ : (ι → 𝔸[E]) →ₗ[𝔸[E]] 𝔸[E] :=
      Fintype.linearCombination 𝔸[E] fun i ↦ algebraMap E 𝔸[E] (2 * t * (star γ ᵥ* V.gram) i)
    have hℓ (b : ι → 𝔸[E]) :
        ℓ b = ∑ i, algebraMap E 𝔸[E] (2 * t * (star γ ᵥ* V.gram) i) * b i := by
      simp only [ℓ, Fintype.linearCombination_apply, smul_eq_mul, mul_comm]
    have hker : Z.adelicPoints ≤ LinearMap.ker ℓ := Submodule.adelicPoints_le_iff.2 fun z hzZ ↦ by
      rw [LinearMap.mem_ker, hℓ]
      simp only [← map_mul, ← map_sum, mul_assoc, ← Finset.mul_sum, ← hz, h z hzZ, mul_zero,
        map_zero]
    rw [← hℓ, LinearMap.mem_ker.1 (hker ha), AddChar.map_zero_eq_one]

/-- **The rational vectors are a self-dual lattice** of the adelic Heisenberg datum of a nonzero
skew-adjoint `t ∈ E`: they are isotropic, the characters `u ↦ β_s(x⁻¹γ, u)²` have common kernel
`Λ_V` and are pairwise distinct, and `γ ↦ x⁻¹γ` has finite preimages of compact sets. -/
theorem isSelfDualLattice_rationalVectors (t : E) (ht : t ∈ skewAdjoint E) (ht₀ : t ≠ 0) :
    (adelicHeisenbergDatum ι t ht s).IsSelfDualLattice V.rationalVectors where
  apply_eq_one a b := by
    simp only [adelicHeisenbergDatum_rationalVectors, frameCoords_rationalVectors,
      Function.comp_apply, ← map_mul, ← map_sum, adeleAddChar_algebraMap, Circle.coe_one]
  mem_range_of_forall u hu := by
    rw [mem_range_rationalVectors_iff]
    refine (forall_adeleAddChar_sum_mul_eq_one_iff _).1 fun ξ ↦ ?_
    -- The vector `γ` with `2t (γ* J) = ξ`.
    set γ := star (((2 * t)⁻¹ • ξ) ᵥ* V.gram⁻¹)
    have hγ (i : ι) : 2 * t * (star γ ᵥ* V.gram) i = ξ i := by
      rw [star_star, vecMul_vecMul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 V.isUnit_gram),
        vecMul_one, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (by simpa using ht₀)]
    simpa only [hγ] using (V.adelicHeisenbergDatum_rationalVectors_sq_eq_one_iff t ht γ u).1 (hu γ)
  eq_zero_of_forall γ hγ := by
    -- Testing against `u` with frame coordinates `a` at `i` and `0` elsewhere shows that
    -- `2t (γ* J)_i = 0`, as `ψ` is primitive.
    have h_zero (i : ι) : 2 * t * (star γ ᵥ* V.gram) i = 0 := by
      refine (algebraMap E 𝔸[E]).injective (by_contra fun hne ↦ isPrimitive_adeleAddChar
        hne (DFunLike.ext _ _ fun a ↦ ?_))
      have hψ := (V.adelicHeisenbergDatum_rationalVectors_sq_eq_one_iff t ht γ
        (V.frameCoords.symm (Pi.single i a))).1 (hγ _)
      rwa [ContinuousAddEquiv.apply_symm_apply, Finset.sum_eq_single i
        (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, mul_zero]) (by simp), Pi.single_eq_same,
        ← AddChar.mulShift_apply] at hψ
    have h_vecMul : star γ ᵥ* V.gram = 0 :=
      funext fun i ↦ (mul_eq_zero.1 (h_zero i)).resolve_left (by simpa using ht₀)
    exact star_eq_zero.1
      (vecMul_injective_of_isUnit V.isUnit_gram (h_vecMul.trans (zero_vecMul _).symm))
  finite_preimage K hK := by
    refine (finite_setOf_comp_mem_of_isCompact (hK.image V.frameCoords.continuous)).subset
      fun γ hγ ↦ ⟨_, hγ, V.frameCoords_rationalVectors γ⟩

/-- **The quotient of `𝔸^ι` by the rational vectors is compact**: translating the frame
coordinates by rational vectors brings them into a product of compact sets of representatives of
`𝔸[E] / E`. -/
instance compactSpace_quotient_range_rationalVectors :
    CompactSpace (((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range) := by
  obtain ⟨D, hD, hcover⟩ := exists_isCompact_forall_exists_sub_algebraMap_mem E
  refine QuotientAddGroup.compactSpace_of_isCompact_add_eq_univ
    ((isCompact_univ_pi fun _ ↦ hD).image (map_continuous V.frameCoords.symm))
    (Set.eq_univ_of_forall fun u ↦ ?_)
  choose ξ hξ using fun i ↦ hcover (V.frameCoords u i)
  refine ⟨_, ⟨V.frameCoords u - algebraMap E 𝔸[E] ∘ ξ, fun i _ ↦ hξ i, rfl⟩,
    V.rationalVectors ξ, ⟨ξ, rfl⟩, V.frameCoords.injective ?_⟩
  rw [map_add, ContinuousAddEquiv.apply_symm_apply, frameCoords_rationalVectors, sub_add_cancel]

/-- The finite parts `x_f⁻¹ γ` of the rational vectors of `V` are dense in `𝔸_fⁿ`. -/
theorem denseRange_snd_rationalVectors :
    DenseRange fun γ : ι → E ↦ (V.rationalVectors γ).2 := by
  simpa only [rationalVectors_apply] using
    (FiniteAdeleRing.denseRange_algebraMap (𝓞 E) E).mulVec_comp V.frame.2⁻¹

/-- The infinite parts `x_∞⁻¹ γ` of the rational vectors of `V` are dense in `E_∞ⁿ`. -/
theorem denseRange_fst_rationalVectors :
    DenseRange fun γ : ι → E ↦ (V.rationalVectors γ).1 := by
  simpa only [rationalVectors_apply] using
    (InfiniteAdeleRing.denseRange_algebraMap E).mulVec_comp V.frame.1⁻¹

end FramedHermitianSpace

end TauCeti
