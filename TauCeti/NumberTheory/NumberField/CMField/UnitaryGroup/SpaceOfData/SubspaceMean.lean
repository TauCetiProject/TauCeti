/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.IsotropicMean
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Subspace

/-!
# Means of invariant forms over the adelic points of an isotropic subspace

Let `V = (J, x)` be a hermitian space over a CM field `E` with an adelic frame of signs `s`, and
let `Z` be a subspace of `E^ι` that is isotropic for `J`. Its adelic points `Z(𝔸)` modulo its
rational points `Z(E)` form a compact group (`Submodule.compactSpace_adelicPoints_quotient`). In
the coordinates `x⁻¹ a = V.frameCoords.symm a` the adelic Heisenberg datum `β_s` is trivial on
`Z(𝔸)`, so for a bounded form `Λ` on the space of data `𝒮(V)` with `Λ (ϱ (x⁻¹ γ) f) = Λ f` for
`γ ∈ Z`, the mean `Λ₀ f` of `Λ (ϱ (x⁻¹ a) f)` over `a ∈ Z(𝔸) / Z(E)` is again a bounded form,
invariant under the operators `ϱ (x⁻¹ a)` for all `a ∈ Z(𝔸)` when the measure is right-invariant
(for instance the Haar probability).

## Main definitions

* `TauCeti.FramedHermitianSpace.adelicPointsFrameCoords`: `a ↦ x⁻¹ a` on the adelic points of a
  subspace, as a continuous additive homomorphism.
* `TauCeti.FramedHermitianSpace.subspaceMean`: the mean `Λ₀` of an invariant form over
  `Z(𝔸) / Z(E)`, a bounded form on the space of data.

## Main results

* `Submodule.star_comp_dotProduct_mulVec_comp_eq_zero`: a hermitian form over `E` that vanishes on
  `Z` vanishes on the images of `Z(𝔸)` under a ring homomorphism commuting with conjugation.
* `TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_frameCoords_symm_eq_one`: on the adelic
  points of an isotropic subspace, `β_s (x⁻¹ a, x⁻¹ b) = 1`.
* `TauCeti.FramedHermitianSpace.norm_subspaceMean_le`: `‖Λ₀‖ ≤ ν(Z(𝔸) / Z(E)) ‖Λ‖`.
* `TauCeti.FramedHermitianSpace.subspaceMean_apply_dataHeisenbergRep`: for a right-invariant
  measure, `Λ₀ (ϱ (x⁻¹ a) f) = Λ₀ f` for `a ∈ Z(𝔸)`.

## Provenance

Ported from the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
`src/Lib/Weil/DualPair/ShortIsotropicVectors.lean`, lines 253-412 (`New.Space.adelicPoints`,
`New.Space.ratPoints`, `New.Space.compactSpace_adelicPoints_quotient`, `New.Space.subspaceMean`,
`New.Space.rho_add_of_mem_adelicPoints`, `New.Space.exists_eq_subspaceMean`,
`New.Space.subspaceMean_rho`). There the adelic points carry the factor `x⁻¹`; here they are
Tau Ceti's `Submodule.adelicPoints`, the factor `x⁻¹` is `FramedHermitianSpace.frameCoords.symm`,
the mean is taken for any finite measure on the quotient, and the analytic part is
`TauCeti.HeisenbergDatum.Representation.isotropicMean`.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]

/-- If the form `(u, v) ↦ star u ⬝ᵥ J *ᵥ v` of a matrix `J` over `E` vanishes on a subspace `Z`,
then, for a ring homomorphism `F` out of the adeles that commutes with conjugation on `E`, the
form of the image of `J` vanishes on the images of the adelic points of `Z`:
`star (F ∘ b) ⬝ᵥ J *ᵥ (F ∘ a) = 0` for `a, b ∈ Z(𝔸)`. -/
theorem Submodule.star_comp_dotProduct_mulVec_comp_eq_zero {R : Type*} [CommRing R]
    [StarRing R] (F : 𝔸[E] →+* R)
    (hF : ∀ c : E, F (algebraMap E 𝔸[E] (star c)) = star (F (algebraMap E 𝔸[E] c)))
    {J : Matrix ι ι E} {Z : Submodule E (ι → E)} (hZ : ∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ J *ᵥ η = 0)
    {a b : ι → 𝔸[E]} (ha : a ∈ Z.adelicPoints) (hb : b ∈ Z.adelicPoints) :
    star (F ∘ b) ⬝ᵥ J.map (F.comp (algebraMap E 𝔸[E])) *ᵥ (F ∘ a) = 0 := by
  set J' := J.map (F.comp (algebraMap E 𝔸[E]))
  have h_smul (r : 𝔸[E]) (c : ι → 𝔸[E]) : F ∘ (r • c) = F r • (F ∘ c) :=
    funext fun i ↦ map_mul F r (c i)
  have h_add (c c' : ι → 𝔸[E]) : F ∘ (c + c') = F ∘ c + F ∘ c' :=
    funext fun i ↦ map_add F (c i) (c' i)
  -- The form is `F`-semilinear in its second vector and `star ∘ F`-semilinear in its first.
  let L (w : ι → R) : (ι → 𝔸[E]) →ₛₗ[F] R :=
    { toFun c := w ⬝ᵥ J' *ᵥ (F ∘ c)
      map_add' c c' := by rw [h_add, mulVec_add, dotProduct_add]
      map_smul' r c := by rw [h_smul, mulVec_smul, dotProduct_smul, smul_eq_mul] }
  let L' (v : ι → R) : (ι → 𝔸[E]) →ₛₗ[(starRingEnd R).comp F] R :=
    { toFun c := star (F ∘ c) ⬝ᵥ v
      map_add' c c' := by rw [h_add, star_add, add_dotProduct]
      map_smul' r c := by
        rw [h_smul, star_smul, smul_dotProduct, RingHom.comp_apply, starRingEnd_apply] }
  -- On rational vectors the form is the image of the rational form.
  have h_rat (γ : ι → E) (hγ : γ ∈ Z) (η : ι → E) (hη : η ∈ Z) :
      star (F ∘ fun i ↦ algebraMap E 𝔸[E] (η i)) ⬝ᵥ J' *ᵥ (F ∘ fun i ↦ algebraMap E 𝔸[E] (γ i)) =
        0 := by
    have hstar : star (F ∘ fun i ↦ algebraMap E 𝔸[E] (η i)) =
        F.comp (algebraMap E 𝔸[E]) ∘ star η :=
      funext fun i ↦ (hF (η i)).symm
    have hmul : J' *ᵥ (F ∘ fun i ↦ algebraMap E 𝔸[E] (γ i)) =
        F.comp (algebraMap E 𝔸[E]) ∘ (J *ᵥ γ) :=
      funext fun i ↦ ((F.comp (algebraMap E 𝔸[E])).map_mulVec J γ i).symm
    rw [hstar, hmul, ← RingHom.map_dotProduct, hZ η hη γ hγ, map_zero]
  have h_left (η : ι → E) (hη : η ∈ Z) :
      Z.adelicPoints ≤ LinearMap.ker (L (star (F ∘ fun i ↦ algebraMap E 𝔸[E] (η i)))) :=
    Submodule.adelicPoints_le_iff.2 fun γ hγ ↦ h_rat γ hγ η hη
  exact (Submodule.adelicPoints_le_iff (N := LinearMap.ker (L' (J' *ᵥ (F ∘ a)))).2
    fun η hη ↦ h_left η hη ha) hb

namespace TauCeti.FramedHermitianSpace

variable [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- A change of coordinates `y` with `y* A = J x` and `x y = 1`, over an `E`-algebra, carries the
form of `A` to the form of `J`: `(y b)* A (y a) = b* J a`. With `y = x⁻¹` this compares the
adelic datum in the coordinates `x⁻¹ a` with the form of `J` at the infinite places
(`A = diag(s)`) and at the finite places (`A = 1`). -/
theorem star_mulVec_dotProduct_mulVec_mulVec {R : Type*} [CommRing R] [StarRing R]
    [Algebra E R] {x y A : Matrix ι ι R} (h : star y * A = V.gram.map (algebraMap E R) * x)
    (hxy : x * y = 1) (a b : ι → R) :
    star (y *ᵥ b) ⬝ᵥ A *ᵥ (y *ᵥ a) = star b ⬝ᵥ V.gram.map (algebraMap E R) *ᵥ a := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ← star_eq_conjTranspose, h,
    mul_assoc, hxy, mul_one]

/-- **The adelic points of an isotropic subspace are isotropic for the adelic datum.** If `Z` is
isotropic for the form of `J`, then `β_s (x⁻¹ a, x⁻¹ b) = 1` for all adelic points `a, b` of `Z`
and every adelic Heisenberg datum `β_s`. -/
theorem adelicHeisenbergDatum_frameCoords_symm_eq_one (t : E) (ht : t ∈ skewAdjoint E)
    {Z : Submodule E (ι → E)} (hZ : ∀ γ ∈ Z, ∀ η ∈ Z, V.gramForm γ η = 0) {a b : ι → 𝔸[E]}
    (ha : a ∈ Z.adelicPoints) (hb : b ∈ Z.adelicPoints) :
    adelicHeisenbergDatum ι t ht s (V.frameCoords.symm a) (V.frameCoords.symm b) = 1 := by
  have hZ' : ∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ V.gram *ᵥ η = 0 := fun γ hγ η hη ↦ by
    rw [← gramForm_apply, hZ γ hγ η hη]
  -- The components of adeles are values of the ring homomorphisms `RingHom.fst` and
  -- `RingHom.snd`, which restrict on `E` to its embeddings in the infinite and finite adeles.
  have h_fst : star (fun i ↦ (b i).1) ⬝ᵥ V.gram.map (algebraMap E (InfiniteAdeleRing E)) *ᵥ
      (fun i ↦ (a i).1) = 0 :=
    Submodule.star_comp_dotProduct_mulVec_comp_eq_zero
      (RingHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E]) (fun c ↦ algebraMap_star_comm c) hZ' ha hb
  have h_snd : star (fun i ↦ (b i).2) ⬝ᵥ V.gram.map (algebraMap E 𝔸ᶠ[E]) *ᵥ
      (fun i ↦ (a i).2) = 0 :=
    Submodule.star_comp_dotProduct_mulVec_comp_eq_zero
      (RingHom.snd (InfiniteAdeleRing E) 𝔸ᶠ[E]) (fun c ↦ algebraMap_star_comm c) hZ' ha hb
  rw [adelicHeisenbergDatum_apply, frameCoords_symm_apply, frameCoords_symm_apply,
    V.star_mulVec_dotProduct_mulVec_mulVec V.star_inv_frame_fst_mul_diagonal (Units.mul_inv _),
    ← one_mulVec (_ *ᵥ fun i ↦ (a i).2),
    V.star_mulVec_dotProduct_mulVec_mulVec ((mul_one _).trans V.star_inv_frame_snd)
      (Units.mul_inv _), h_fst, h_snd]
  simp

/-- The coordinates `x⁻¹ a` of the adelic points `a` of a subspace `Z`. -/
def adelicPointsFrameCoords (Z : Submodule E (ι → E)) :
    Z.adelicPoints →ₜ+ (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E]) :=
  V.frameCoords.symm.toContinuousAddMonoidHom.comp (.ofClass Z.adelicPoints.subtypeL)

/-- The coordinates `x⁻¹ a` of an adelic point `a` of `Z` are those of `a` as an adelic
vector. -/
@[simp]
theorem adelicPointsFrameCoords_apply (Z : Submodule E (ι → E)) (a : Z.adelicPoints) :
    V.adelicPointsFrameCoords Z a = V.frameCoords.symm a := by
  simp [adelicPointsFrameCoords]

variable {Φ : CMType E} (W : WeilData Φ) {Z : Submodule E (ι → E)}
  (hZ : ∀ γ ∈ Z, ∀ η ∈ Z, V.gramForm γ η = 0) {ℓ : W.spaceOfData s →L[ℂ] ℂ}
  (hℓ : ∀ γ ∈ Z, ∀ f, ℓ (W.dataHeisenbergRep s (V.rationalVectors γ) f) = ℓ f)
  [MeasurableSpace (Z.adelicPoints ⧸ Z.rationalPoints)]
  [OpensMeasurableSpace (Z.adelicPoints ⧸ Z.rationalPoints)]
  (ν : Measure (Z.adelicPoints ⧸ Z.rationalPoints)) [IsFiniteMeasure ν]

include hZ hℓ in
/-- The **mean of an invariant form over the adelic points of an isotropic subspace**: for `Z`
isotropic for the form of `J`, a bounded form `Λ` on the space of data with
`Λ (ϱ (x⁻¹ γ) f) = Λ f` for `γ ∈ Z`, and a finite measure `ν` on `Z(𝔸) / Z(E)`, the bounded form
`f ↦ ∫ Λ (ϱ (x⁻¹ a) f) dν(a)`, the integrand being evaluated at a representative `a` of each
class. -/
def subspaceMean : W.spaceOfData s →L[ℂ] ℂ :=
  (W.dataHeisenbergRep s).isotropicMean (Γ := Z.rationalPoints) (ℓ := ℓ)
    (φ := V.adelicPointsFrameCoords Z) ν
    (fun a b ↦ V.adelicHeisenbergDatum_frameCoords_symm_eq_one _ _ hZ a.property b.property)
    (fun γ hγ f ↦ by
      obtain ⟨z, hz, h⟩ := Submodule.mem_rationalPoints_iff.1 hγ
      rw [adelicPointsFrameCoords_apply, ← h]
      simpa [rationalVectors_eq_frameCoords_symm, Function.comp_def] using hℓ z hz f)

/-- The mean of an invariant form over `Z(𝔸) / Z(E)` is the integral of `Λ (ϱ (x⁻¹ a) f)`. -/
theorem subspaceMean_apply (f : W.spaceOfData s) :
    V.subspaceMean W hZ hℓ ν f =
      ∫ q, ℓ (W.dataHeisenbergRep s (V.frameCoords.symm (Quotient.out q : Z.adelicPoints)) f)
        ∂ν := by
  simp only [← adelicPointsFrameCoords_apply]
  exact HeisenbergDatum.Representation.isotropicMean_apply _ _ _ _ f

/-- The mean of an invariant form over `Z(𝔸) / Z(E)` has norm at most `ν(Z(𝔸) / Z(E)) ‖Λ‖`. -/
theorem norm_subspaceMean_le : ‖V.subspaceMean W hZ hℓ ν‖ ≤ ν.real Set.univ * ‖ℓ‖ :=
  HeisenbergDatum.Representation.norm_isotropicMean_le _ _ _ _

/-- For a right-invariant measure on `Z(𝔸) / Z(E)`, such as the Haar probability, the mean `Λ₀`
of an invariant form satisfies `Λ₀ (ϱ (x⁻¹ a) f) = Λ₀ f` for every adelic point `a` of `Z`. -/
theorem subspaceMean_apply_dataHeisenbergRep [MeasurableAdd (Z.adelicPoints ⧸ Z.rationalPoints)]
    [ν.IsAddRightInvariant] {a : ι → 𝔸[E]} (ha : a ∈ Z.adelicPoints) (f : W.spaceOfData s) :
    V.subspaceMean W hZ hℓ ν (W.dataHeisenbergRep s (V.frameCoords.symm a) f) =
      V.subspaceMean W hZ hℓ ν f := by
  rw [← V.adelicPointsFrameCoords_apply Z ⟨a, ha⟩]
  exact HeisenbergDatum.Representation.isotropicMean_apply_map _ _ _ _ _ f

end TauCeti.FramedHermitianSpace
