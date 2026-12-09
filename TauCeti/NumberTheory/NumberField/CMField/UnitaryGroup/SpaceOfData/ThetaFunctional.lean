/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.ThetaFunctional
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Annihilator
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Theta functionals on the space of data

Let `E` be a CM field and `V = (J, x)` a hermitian space with an adelic frame of signs `s` on `ι`
(`TauCeti.FramedHermitianSpace`), so that `x* J x = diag(s)` at the infinite places and
`x* J x = 1` at the finite places. Its **rational vectors** are the lattice
`Λ_V = x⁻¹ E^ι = {(x_∞⁻¹ γ, x_f⁻¹ γ) : γ ∈ E^ι}` in `𝔸^ι = E_∞^ι × 𝔸_f^ι`.

For `t ∈ E` with `conj t = -t` and `t ≠ 0`, `Λ_V` is a self-dual lattice of the adelic Heisenberg
datum `β_s(x, y) = ψ(t · y* ε_s x)` (`TauCeti.HeisenbergDatum.IsSelfDualLattice`), and
`𝔸^ι / Λ_V` is compact. In the frame coordinates `w = x u` of `𝔸^ι` the datum against a rational
vector reads `β_s(u, x⁻¹γ) = ψ(Σ_i t (γ* J)_i w_i)`, because the frame equations turn
`(x⁻¹)* ε_s` into `J x`. So isotropy is the triviality of `ψ` on `E`, and the separation and
injectivity of the characters `u ↦ β_s(x⁻¹γ, u)²` are the facts that `E^ι` is its own annihilator in
`𝔸^ι` and that `ψ` is primitive.

On the space of data `𝒮(V)` (`TauCeti.WeilData.spaceOfData`), the datum is the one of `t = j/2`,
and the abstract theory of theta functionals of
`TauCeti.Analysis.HeisenbergModel.ThetaFunctional` applies to `Λ_V`: theta functionals exist and
every invariant bounded form is a multiple of one, the summation formula holds, and a vector is
determined by its theta function.

## Main definitions

* `TauCeti.FramedHermitianSpace.frameCoords`: the frame coordinates `u ↦ x u` of `𝔸^ι`, read in
  `𝔸[E]^ι`.
* `TauCeti.FramedHermitianSpace.rationalVectors`: the lattice `γ ↦ x⁻¹ γ` of rational vectors.

## Main results

* `TauCeti.FramedHermitianSpace.star_inv_frame_fst_mul_diagonal`,
  `TauCeti.FramedHermitianSpace.star_inv_frame_snd`: the frame equations as
  `(x_∞⁻¹)* diag(s) = J x_∞` and `(x_f⁻¹)* = J x_f`.
* `TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_rationalVectors`: the adelic datum against a
  rational vector in frame coordinates, and
  `TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_rationalVectors_sq_eq_one_iff`: the kernels of
  the characters `u ↦ β_s(x⁻¹γ, u)²`.
* `TauCeti.FramedHermitianSpace.isSelfDualLattice_rationalVectors`: `Λ_V` is a self-dual lattice of
  the adelic Heisenberg datum.
* `TauCeti.FramedHermitianSpace.isClosed_range_rationalVectors`,
  `TauCeti.FramedHermitianSpace.compactSpace_quotient_range_rationalVectors`: `Λ_V` is closed and
  `𝔸^ι / Λ_V` is compact.
* `TauCeti.WeilData.exists_isThetaFunctional`, `TauCeti.WeilData.eq_smul_of_isThetaFunctional`:
  theta functionals on the space of data exist and are unique up to a scalar.
* `TauCeti.WeilData.hasSum_mul_innerSL_dataHeisenbergRep`,
  `TauCeti.WeilData.hasSum_innerSL_dataHeisenbergRep`: the summation formula.
* `TauCeti.WeilData.innerSL_eq_integral`, `TauCeti.WeilData.injective_apply_dataHeisenbergRep`:
  the inner product as a mean of theta functions, and theta functions determine vectors.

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

/-! ### Frame coordinates and rational vectors -/

/-- The **frame coordinates** `u ↦ x u` of `𝔸^ι = E_∞^ι × 𝔸_f^ι`, read in `𝔸[E]^ι`: the
coordinate at `i` is the adele `((x_∞ u_∞) i, (x_f u_f) i)`. -/
def frameCoords : ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) ≃ₜ+ (ι → 𝔸[E]) :=
  ContinuousAddEquiv.trans
    { toFun u := ((↑V.frame.1 : Matrix ι ι _) *ᵥ u.1, (↑V.frame.2 : Matrix ι ι _) *ᵥ u.2)
      invFun u := ((↑V.frame.1⁻¹ : Matrix ι ι _) *ᵥ u.1, (↑V.frame.2⁻¹ : Matrix ι ι _) *ᵥ u.2)
      left_inv u := by simp [mulVec_mulVec]
      right_inv u := by simp [mulVec_mulVec]
      map_add' u v := by simp [mulVec_add]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
    (adelicVectorEquiv (𝓞 E) E ι)

/-- The frame coordinates of `u` at `i` are the adele `((x_∞ u_∞) i, (x_f u_f) i)`. -/
@[simp]
theorem frameCoords_apply (u : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) (i : ι) :
    V.frameCoords u i =
      (((↑V.frame.1 : Matrix ι ι _) *ᵥ u.1) i, ((↑V.frame.2 : Matrix ι ι _) *ᵥ u.2) i) :=
  adelicVectorEquiv_apply _ i

/-- The adelic vector with frame coordinates `w` is `(x_∞⁻¹ w_∞, x_f⁻¹ w_f)`. -/
@[simp]
theorem frameCoords_symm_apply (w : ι → 𝔸[E]) :
    V.frameCoords.symm w = ((↑V.frame.1⁻¹ : Matrix ι ι _) *ᵥ fun i ↦ (w i).1,
      (↑V.frame.2⁻¹ : Matrix ι ι _) *ᵥ fun i ↦ (w i).2) :=
  V.frameCoords.injective <| by
    rw [ContinuousAddEquiv.apply_symm_apply]
    funext i
    simp [mulVec_mulVec]

/-- The **rational vectors** `Λ_V = x⁻¹ E^ι` of `V`: the map `γ ↦ (x_∞⁻¹ γ, x_f⁻¹ γ)` from `E^ι`
to `𝔸^ι = E_∞^ι × 𝔸_f^ι`. -/
def rationalVectors : (ι → E) →+ (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E]) :=
  V.frameCoords.symm.toAddEquiv.toAddMonoidHom.comp
    ((algebraMap E 𝔸[E]).toAddMonoidHom.compLeft ι)

/-- The rational vector of `γ` is `(x_∞⁻¹ γ, x_f⁻¹ γ)`. -/
theorem rationalVectors_apply (γ : ι → E) :
    V.rationalVectors γ =
      ((↑V.frame.1⁻¹ : Matrix ι ι _) *ᵥ (algebraMap E (InfiniteAdeleRing E) ∘ γ),
        (↑V.frame.2⁻¹ : Matrix ι ι _) *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ γ)) := by
  simp [rationalVectors, Function.comp_def, AdeleRing.algebraMap_fst_def,
    AdeleRing.algebraMap_snd_def]

/-- In frame coordinates, the rational vector of `γ` is the diagonal image of `γ`. -/
@[simp]
theorem frameCoords_rationalVectors (γ : ι → E) :
    V.frameCoords (V.rationalVectors γ) = algebraMap E 𝔸[E] ∘ γ :=
  -- By definition, `V.rationalVectors γ` is `V.frameCoords.symm (algebraMap E 𝔸[E] ∘ γ)`.
  V.frameCoords.apply_symm_apply _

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

/-- At the infinite places, the frame equation `x* J x = diag(s)` gives `(x⁻¹)* diag(s) = J x`. -/
theorem star_inv_frame_fst_mul_diagonal :
    star (↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *
        diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) =
      V.gram.map (algebraMap E _) * (↑V.frame.1 : Matrix ι ι (InfiniteAdeleRing E)) := by
  rw [← V.star_mul_gram_mul_fst, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← star_mul,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, star_one, Matrix.one_mul]

/-- At the finite places, the frame equation `x* J x = 1` gives `(x⁻¹)* = J x`. -/
theorem star_inv_frame_snd :
    star (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) =
      V.gram.map (algebraMap E _) * (↑V.frame.2 : Matrix ι ι 𝔸ᶠ[E]) := by
  rw [← Matrix.mul_one (star _), ← V.star_mul_gram_mul_snd, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← star_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, star_one,
    Matrix.one_mul]

/-- **The adelic datum against a rational vector, in frame coordinates**:
`β_s(u, x⁻¹γ) = ψ(Σ_i t (γ* J)_i (x u)_i)`, where `ψ` is the standard character of the adeles. -/
theorem adelicHeisenbergDatum_rationalVectors (t : E) (ht : t ∈ skewAdjoint E)
    (u : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) (γ : ι → E) :
    adelicHeisenbergDatum ι t ht s u (V.rationalVectors γ) =
      adeleAddChar E (∑ i, algebraMap E 𝔸[E] (t * (star γ ᵥ* V.gram) i) * V.frameCoords u i) := by
  have h_star {R : Type _} [CommRing R] [StarRing R] [Algebra E R] [StarModule E R] :
      star (algebraMap E R ∘ γ) = algebraMap E R ∘ star γ :=
    funext fun i ↦ (algebraMap_star_comm (γ i)).symm
  have h_vecMul {R : Type _} [CommRing R] [Algebra E R] :
      (algebraMap E R ∘ star γ) ᵥ* V.gram.map (algebraMap E R) =
        algebraMap E R ∘ (star γ ᵥ* V.gram) :=
    funext fun i ↦ ((algebraMap E R).map_vecMul V.gram (star γ) i).symm
  have h_sum {R : Type _} [CommRing R] [Algebra E R] (v : ι → R) :
      algebraMap E R t * ((algebraMap E R ∘ (star γ ᵥ* V.gram)) ⬝ᵥ v) =
        ∑ i, algebraMap E R (t * (star γ ᵥ* V.gram) i) * v i := by
    simp only [dotProduct, Finset.mul_sum, map_mul, Function.comp_apply, mul_assoc]
  rw [adelicHeisenbergDatum_apply, rationalVectors_apply, AddChar.map_sum_eq_prod]
  simp only [adeleAddChar_algebraMap_mul, Finset.prod_mul_distrib, frameCoords_apply]
  congr 1
  · rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose,
      star_inv_frame_fst_mul_diagonal, ← vecMul_vecMul, ← dotProduct_mulVec, h_star, h_vecMul,
      h_sum, AddChar.map_sum_eq_prod]
  · rw [star_mulVec, ← star_eq_conjTranspose, star_inv_frame_snd, ← vecMul_vecMul,
      ← dotProduct_mulVec, h_star, h_vecMul, h_sum, AddChar.map_sum_eq_prod]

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
    rw [← star_eq_zero, ← vecMul_one (star γ),
      ← mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 V.isUnit_gram), ← vecMul_vecMul, h_vecMul,
      zero_vecMul]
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

end FramedHermitianSpace

/-! ### Theta functionals on the space of data -/

namespace WeilData

open ReproducingModel

variable {Φ : CMType E} (W : WeilData Φ) {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {ν : Measure (((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}

/-- The rational vectors `Λ_V` are a self-dual lattice of the Heisenberg datum
`β_s(x, y) = ψ(½ j · y* ε_s x)` of the space of data. -/
theorem isSelfDualLattice_rationalVectors :
    (adelicHeisenbergDatum ι (W.j / 2) W.half_j_mem_skewAdjoint s).IsSelfDualLattice
      V.rationalVectors :=
  V.isSelfDualLattice_rationalVectors _ _ (div_ne_zero W.j_ne_zero two_ne_zero)

variable [ν.IsAddRightInvariant] {ℓ θ : W.spaceOfData s →L[ℂ] ℂ}

/-- On the space of data, `⟨f, f'⟩` is the mean over `𝔸^ι / Λ_V` of `f'(y) · conj f(y)`, where
`f(y) = θ(ϱ(y) f)` is the theta function of `f` for a theta functional `θ`. -/
theorem innerSL_eq_integral [IsFiniteMeasure ν] (hθ : IsThetaFunctional V.rationalVectors ν θ)
    (f f' : W.spaceOfData s) :
    innerSL f f' = ∫ q, θ (W.dataHeisenbergRep s (Quotient.out q) f') *
      conj (θ (W.dataHeisenbergRep s (Quotient.out q) f)) ∂ν := by
  rw [dataHeisenbergRep_eq]
  exact hθ.innerSL_eq_integral f f'

/-- **Theta functions determine vectors** of the space of data: for a theta functional `θ`, the
map `f ↦ (y ↦ θ(ϱ(y) f))` is injective. -/
theorem injective_apply_dataHeisenbergRep [IsFiniteMeasure ν]
    (hθ : IsThetaFunctional V.rationalVectors ν θ) :
    Function.Injective fun (f : W.spaceOfData s) y ↦ θ (W.dataHeisenbergRep s y f) := by
  rw [dataHeisenbergRep_eq]
  exact hθ.injective_apply_heisenbergRep

variable [IsProbabilityMeasure ν]

/-- **Theta functionals exist** on the space of data, for the rational vectors `Λ_V` and a
right-invariant probability measure `ν` on `𝔸^ι / Λ_V`. -/
theorem exists_isThetaFunctional :
    ∃ θ : W.spaceOfData s →L[ℂ] ℂ, IsThetaFunctional V.rationalVectors ν θ :=
  ReproducingModel.exists_isThetaFunctional (W.isSelfDualLattice_rationalVectors V)

/-- **Uniqueness of theta functionals** on the space of data: a bounded form `ℓ` invariant under
`ϱ(Λ_V)` is the multiple of a theta functional `θ` by the mean of
`ℓ(ϱ(x) vac) · conj θ(ϱ(x) vac)` over `𝔸^ι / Λ_V`. -/
theorem eq_smul_of_isThetaFunctional (hθ : IsThetaFunctional V.rationalVectors ν θ)
    (hℓ : IsLatticeInvariant V.rationalVectors ℓ) :
    ℓ = (∫ q, ℓ (W.dataHeisenbergRep s (Quotient.out q) (W.dataVacuum s)) *
      conj (θ (W.dataHeisenbergRep s (Quotient.out q) (W.dataVacuum s))) ∂ν) • θ := by
  rw [dataHeisenbergRep_eq, dataVacuum_eq]
  exact hθ.eq_smul (W.isSelfDualLattice_rationalVectors V) hℓ

/-- **The summation formula** on the space of data: for bounded forms `ℓ`, `ℓ'` invariant under
`ϱ(Λ_V)` and `c` the mean of `ℓ(ϱ(x) vac) · conj ℓ'(ϱ(x) vac)` over `𝔸^ι / Λ_V`,
`Σ_{γ ∈ E^ι} c · ⟨f', ϱ(x⁻¹γ) f⟩ = ℓ(f) · conj ℓ'(f')`, the series converging absolutely. -/
theorem hasSum_mul_innerSL_dataHeisenbergRep {ℓ' : W.spaceOfData s →L[ℂ] ℂ}
    (hℓ : IsLatticeInvariant V.rationalVectors ℓ) (hℓ' : IsLatticeInvariant V.rationalVectors ℓ')
    (f f' : W.spaceOfData s) :
    HasSum (fun γ ↦ (∫ q, ℓ (W.dataHeisenbergRep s (Quotient.out q) (W.dataVacuum s)) *
        conj (ℓ' (W.dataHeisenbergRep s (Quotient.out q) (W.dataVacuum s))) ∂ν) *
          innerSL f' (W.dataHeisenbergRep s (V.rationalVectors γ) f))
      (ℓ f * conj (ℓ' f')) := by
  rw [dataHeisenbergRep_eq, dataVacuum_eq]
  exact hℓ.hasSum_mul_innerSL (W.isSelfDualLattice_rationalVectors V) hℓ' f f'

/-- **The summation formula for a theta functional** on the space of data:
`Σ_{γ ∈ E^ι} ⟨f', ϱ(x⁻¹γ) f⟩ = θ(f) · conj θ(f')`, the series converging absolutely. -/
theorem hasSum_innerSL_dataHeisenbergRep (hθ : IsThetaFunctional V.rationalVectors ν θ)
    (f f' : W.spaceOfData s) :
    HasSum (fun γ ↦ innerSL f' (W.dataHeisenbergRep s (V.rationalVectors γ) f))
      (θ f * conj (θ f')) := by
  rw [dataHeisenbergRep_eq]
  exact hθ.hasSum_innerSL (W.isSelfDualLattice_rationalVectors V) f f'

end WeilData

end TauCeti
