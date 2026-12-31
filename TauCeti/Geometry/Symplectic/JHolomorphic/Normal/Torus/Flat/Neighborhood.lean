/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.FlatLine.Frame
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Label
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Analysis.Complex.Circle.Torsion
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal.Frame.Neighborhood
import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal.Frame.Unitary
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pushforward
import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure.Integral
import TauCeti.Geometry.Symplectic.Manifold.NeighborhoodGerm
import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis.Pullback
import TauCeti.Geometry.Symplectic.Manifold.Torus.Area

/-!
# The flat neighbourhood of a square-zero torus

Let `X` be a four-manifold with a symplectic form `σ` and a compatible almost complex structure `J`,
and let `C ⊆ X` be an embedded pseudoholomorphic torus with topologically trivial normal line, as
recorded by `TauCeti.NormallyFramedTorus`. This file puts a neighbourhood of `C` into the flat model
used by Taubes to count multiple covers of square-zero tori.

The model is the flat line `FlatLine ψ = (ℂ × ℂ) / L` of a unitary character `ψ` of a lattice
`L ⊆ ℂ`, with its integrable complex structure and its coupling form
`π^* ω_C + d((|y|² / 2) (dθ + A))`, the quotient of the standard form of `ℂ × ℂ`. A **flat tube**
(`TauCeti.IsFlatTube`) is a partial diffeomorphism `Φ : FlatLine ψ → X` defined near the zero
section which is symplectic and pseudoholomorphic.

* **Symplectic normal form**
  (`TauCeti.NormallyFramedTorus.exists_isSymplecticMapOn_couplingForm`). Let `L` be any full lattice
  whose covolume is the area of `C`. By Moser's theorem the area form of `C` is that of `ℂ / L`.
  A symplectic normal frame `(v, J v)` of `C` and a symplectic normal frame of the zero section of
  `FlatLine ψ`, both with pairing `1`, have the same matrix of pairings, so the symplectic
  neighbourhood theorem gives a symplectomorphism from a neighbourhood of the zero section to a
  neighbourhood of `C`. It matches the full ambient forms along `C`, and it exists for every `ψ`.
* **Installation of the complex structure**
  (`TauCeti.NormallyFramedTorus.exists_compatible_isFlatTube`). The complex structure of the model
  is pushed forward to a smaller neighbourhood of `C` and extended by `J` to a `σ`-compatible almost
  complex structure on `X` which is unchanged outside a prescribed neighbourhood of `C`. It is
  integrable on the tube (`TauCeti.IsFlatTube.nijenhuis_eq_zero`).
* **Uniqueness of the core** (`TauCeti.IsFlatTube.range_eq_of_isPseudoholomorphic`). If `ψ` has
  infinite order, every nonconstant compact curve in the tube is the core. Such characters exist on
  every full lattice, so every square-zero torus has such a tube
  (`TauCeti.NormallyFramedTorus.exists_compatible_isFlatTube_not_isOfFinOrder`).

## Main definitions

* `TauCeti.IsFlatTube σ J Φ`: `Φ` is a flat tube in `(X, σ, J)`.

## Main results

* `TauCeti.IsFlatTube.restrOpen`: a flat tube restricts to every open neighbourhood of the zero
  section.
* `TauCeti.IsFlatTube.nijenhuis_eq_zero`: the almost complex structure is integrable on a flat
  tube.
* `TauCeti.IsFlatTube.isPseudoholomorphic_comp_zeroSection`: the core of a flat tube is a
  pseudoholomorphic torus.
* `TauCeti.IsFlatTube.range_eq_of_isPseudoholomorphic`: it is the only compact curve in the tube
  when the holonomy has infinite order.
* `TauCeti.NormallyFramedTorus.exists_isNormalFamily`: the symplectic normal frame `(v, J v)` of a
  framed torus.
* `TauCeti.NormallyFramedTorus.exists_diffeomorph_mpullback_eq`: the comparison of its area form
  with that of a flat torus of the same area.
* `TauCeti.NormallyFramedTorus.exists_isSymplecticMapOn_couplingForm`,
  `TauCeti.NormallyFramedTorus.exists_compatible_isFlatTube`,
  `TauCeti.NormallyFramedTorus.exists_compatible_isFlatTube_not_isOfFinOrder`: the existence of
  symplectic tubes, of flat tubes, and of flat tubes of infinite order.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (square-zero tori and the flat model of their normal bundles).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Sections 3.2 and 3.4 (Moser's theorem and the symplectic neighbourhood
  theorem).
-/

public section

noncomputable section

open Bundle Module Set TopologicalSpace
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure FlatLine

variable {W H' X : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'}
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {J : SmoothAlmostComplexStructure I' X} {σ : SmoothTwoForm I' X}
  {L : Submodule ℤ ℂ} [DiscreteTopology L] {ψ : AddChar L Circle}

/-- **Flat tubes.** Let `σ` be a two-form and `J` an almost complex structure on `X`, and let `ψ` be
a unitary character of a lattice in `ℂ`. A partial diffeomorphism `Φ` from the flat line of `ψ` to
`X` is a flat tube if it is defined near the zero section, pulls `σ` back to the coupling form, and
is pseudoholomorphic for the complex structure of the flat line. The image of the zero section is
the core of the tube. -/
structure IsFlatTube (σ : SmoothTwoForm I' X) (J : SmoothAlmostComplexStructure I' X)
    (Φ : PartialDiffeomorph 𝓘(ℝ, ℂ × ℂ) I' (FlatLine ψ) X ∞) : Prop where
  /-- The tube is defined near the zero section. -/
  range_zeroSection_subset : range (zeroSection ψ) ⊆ Φ.source
  /-- The tube pulls `σ` back to the coupling form. -/
  isSymplecticMapOn : SmoothTwoForm.IsSymplecticMapOn (couplingForm ψ) σ Φ Φ.source
  /-- The tube is holomorphic from the flat line to `(X, J)`. -/
  isPseudoholomorphicAt : ∀ p ∈ Φ.source,
    IsPseudoholomorphicAt (ofComplexManifold (ℂ × ℂ) (FlatLine ψ)) J Φ p

namespace IsFlatTube

variable {Φ : PartialDiffeomorph 𝓘(ℝ, ℂ × ℂ) I' (FlatLine ψ) X ∞}

/-- **Restriction of a flat tube.** A flat tube restricted to an open neighbourhood of the zero
section is a flat tube. -/
theorem restrOpen (h : IsFlatTube σ J Φ) {s : Set (FlatLine ψ)} (hs : IsOpen s)
    (hzs : range (zeroSection ψ) ⊆ s) : IsFlatTube σ J (Φ.restrOpen s hs) where
  range_zeroSection_subset := by
    rw [PartialDiffeomorph.restrOpen_source]
    exact subset_inter h.range_zeroSection_subset hzs
  isSymplecticMapOn := Φ.isSymplecticMapOn_restrOpen h.isSymplecticMapOn hs
  isPseudoholomorphicAt p hp := by
    rw [PartialDiffeomorph.restrOpen_source] at hp
    rw [PartialDiffeomorph.coe_restrOpen]
    exact h.isPseudoholomorphicAt p hp.1

/-- The core of a flat tube is a pseudoholomorphic torus. -/
theorem isPseudoholomorphic_comp_zeroSection (h : IsFlatTube σ J Φ) :
    IsPseudoholomorphic (ofComplexManifold ℂ (AddAction.orbitRel.Quotient L ℂ)) J
      (Φ ∘ zeroSection ψ) :=
  isPseudoholomorphic_iff.2 fun q ↦
    (h.isPseudoholomorphicAt _ (h.range_zeroSection_subset (mem_range_self q))).comp
      (isPseudoholomorphicAt_ofComplexManifold_iff.2
        ((contMDiff_zeroSection ψ ⊤).mdifferentiableAt (by simp)))

/-- **The complex structure of a flat tube is integrable.** On the image of a flat tube, `J` has
vanishing Nijenhuis tensor. -/
theorem nijenhuis_eq_zero [FiniteDimensional ℝ W] (h : IsFlatTube σ J Φ) {y : X}
    (hy : y ∈ Φ.target) : J.nijenhuis y = 0 := by
  have hx := Φ.map_target hy
  have hd := Φ.isInvertible_mfderiv (by simp) hx
  -- The tube carries the integrable structure of the flat line to `J` near `Φ⁻¹ y`.
  have hN := mfderiv_nijenhuis_of_eventually (J₀ := ofComplexManifold (ℂ × ℂ) (FlatLine ψ))
    ((Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hx)).of_le (by simp)) <| by
      filter_upwards [Φ.open_source.mem_nhds hx] with p hp
      exact ⟨Φ.isInvertible_mfderiv (by simp) hp,
        (h.isPseudoholomorphicAt p hp).mfderiv_apply_commute⟩
  rw [nijenhuis_ofComplexManifold] at hN
  rw [← Φ.right_inv hy]
  ext v w
  obtain ⟨v, rfl⟩ := hd.surjective v
  obtain ⟨w, rfl⟩ := hd.surjective w
  simpa using (hN v w).symm

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [CompactSpace S] [ConnectedSpace S] [T2Space S]

/-- **The core is the only compact curve in a flat tube of infinite order.** If no positive power of
the holonomy `ψ` is trivial, every nonconstant pseudoholomorphic map from a compact connected
Riemann surface to `X` whose image lies in the tube has the core as its image. -/
theorem range_eq_of_isPseudoholomorphic [IsZLattice ℝ L] (h : IsFlatTube σ J Φ)
    (hψ : ¬IsOfFinOrder ψ) {u : S → X} (hu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x x', u x ≠ u x') (hr : range u ⊆ Φ.target) :
    range u = range (Φ ∘ zeroSection ψ) := by
  have hmem (x : S) : u x ∈ Φ.target := hr (mem_range_self x)
  have hinv (x : S) : Φ (Φ.symm (u x)) = u x := Φ.right_inv (hmem x)
  have hsrc (x : S) : Φ.symm (u x) ∈ Φ.source := Φ.map_target (hmem x)
  -- Read in the flat line, the curve is holomorphic.
  have hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) (Φ.symm ∘ u) := fun x ↦
    isPseudoholomorphicAt_ofComplexManifold_iff.1 <|
      IsPseudoholomorphicAt.of_comp (v := Φ)
        (by
          have hcomp : Φ ∘ Φ.symm ∘ u = u := funext hinv
          rw [hcomp]
          exact isPseudoholomorphic_iff.1 hu x)
        (h.isPseudoholomorphicAt _ (hsrc x))
        (Φ.isInvertible_mfderiv (by simp) (hsrc x)).injective
        ((Φ.symm.mdifferentiableAt (by simp) (hmem x)).comp x
          (isPseudoholomorphic_iff.1 hu x).mdifferentiableAt)
  have : IsManifold 𝓘(ℂ) 1 S := .of_le (n := ∞) (by simp)
  have hrange := range_eq_range_zeroSection_of_mdifferentiable hhol
    (by
      obtain ⟨x, x', hx⟩ := hne
      exact ⟨x, x', fun h' ↦ hx (by rw [← hinv x, ← hinv x']; exact congrArg Φ h')⟩) hψ
  rw [range_comp, ← hrange, ← range_comp]
  exact congrArg range (funext hinv).symm

end IsFlatTube

/-! ### The flat neighbourhood -/

namespace NormallyFramedTorus

/-- The complex line `ℂ` is the model fibre of the normal line of a curve. -/
local instance instFactFinrankComplexFlatNeighborhood : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) :=
  ⟨by simp⟩

variable [FiniteDimensional ℝ W] {hW : finrank ℝ W = 4} (T : NormallyFramedTorus J hW)

/-- **The symplectic normal frame of a framed torus.** For every form `σ` compatible with `J`, a
normally framed pseudoholomorphic torus has a smooth normal field `v`, depending on `σ`, for which
`(v, J v)` is a symplectic normal frame with `σ(v, J v) = 1`: a symplectic normal family of two
vectors, the codimension. -/
theorem exists_isNormalFamily (hσ : σ.Compatible J) :
    ∃ v : Π x, TangentSpace I' (T.toSmoothEmbedding x),
      σ.IsNormalFamily 𝓘(ℝ, ℂ) T.toSmoothEmbedding !![0, 1; -1, 0]
        ![v, fun x ↦ J (T.toSmoothEmbedding x) (v x)] := by
  let := T.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
  let := T.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
  let JN := T.toSmoothEmbedding.normalComplexStructure (P := ℂ) (by simp) J (by simp [hW])
    fun x ↦ SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt (by simp)
      (T.isPseudoholomorphic.isPseudoholomorphicAt x)
  refine T.toSmoothEmbedding.exists_isNormalFamily_of_isPseudoholomorphic hσ T.isPseudoholomorphic
    (P := ℂ) (by simp [hW]) (fun x ↦ JN.fiberEquiv x (T.frame x))
    (fun x ↦ (JN.fiberEquiv x).map_ne_zero_iff.2 (T.frame_ne_zero x)) ?_
  refine ((JN.totalSpaceDiffeomorph ℂ (T.toSmoothEmbedding.contMDiff_normalComplexStructure
    (by simp) J (by simp) (by simp [hW]) _)).contMDiff.comp T.contMDiff_frame).congr fun x ↦ ?_
  exact (JN.totalSpaceDiffeomorph_apply ℂ _ ⟨x, T.frame x⟩).symm

variable [I'.Boundaryless] [T2Space X] [SecondCountableTopology X]
  (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L] (ψ : AddChar L Circle)

omit [I'.Boundaryless] [T2Space X] [SecondCountableTopology X] in
/-- **The area form of a pseudoholomorphic torus is flat.** If the area of the framed torus `T` for
a compatible form `σ` is the covolume of the lattice `L`, then `T` with the area form induced by `σ`
is symplectomorphic to the flat torus `ℂ / L`. The lattice `L` need not be that of `T`. -/
theorem exists_diffeomorph_mpullback_eq (hσ : σ.Compatible J)
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) (ℂ ⧸ T.lattice) (Fin 2))
    (hL : |integralTopForm o (SmoothForm.mpullback T.toSmoothEmbedding
      T.toSmoothEmbedding.contMDiff σ).val| = ZLattice.covolume L) :
    ∃ f : (ℂ ⧸ T.lattice) ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AddAction.orbitRel.Quotient L ℂ,
      SmoothForm.mpullback f f.contMDiff
          (L.orbitRelQuotientSymplecticForm stdComplexSymplecticForm) =
        SmoothForm.mpullback T.toSmoothEmbedding T.toSmoothEmbedding.contMDiff σ := by
  have : DiscreteTopology T.lattice.toIntSubmodule := inferInstanceAs (DiscreteTopology T.lattice)
  exact (hσ.mpullback T.toSmoothEmbedding.contMDiff T.isPseudoholomorphic fun x ↦
    T.toSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x).isNondegenerate
      |>.exists_diffeomorph_mpullback_orbitRelQuotient_eq _ L
        (T.lattice.toIntSubmodule.orbitRelQuotientDiffeomorphQuotient ∞).symm o hL

/-- **The symplectic tube of a square-zero torus.** Let `T` be a normally framed pseudoholomorphic
torus in a four-manifold with a closed compatible form `σ`, let `L` be a full lattice in `ℂ` whose
covolume is the area of `T`, and let `ψ` be any unitary character of `L`. Then a neighbourhood of
the zero section of the flat line of `ψ`, with its coupling form, is symplectomorphic to a
neighbourhood of `T` in `X`, by a symplectomorphism `Φ` which carries the zero section to `T`
through a diffeomorphism `f` of the tori. -/
theorem exists_isSymplecticMapOn_couplingForm (hσ : σ.Compatible J) (hσc : σ.IsClosed)
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) (ℂ ⧸ T.lattice) (Fin 2))
    (hL : |integralTopForm o (SmoothForm.mpullback T.toSmoothEmbedding
      T.toSmoothEmbedding.contMDiff σ).val| = ZLattice.covolume L) :
    ∃ (f : (ℂ ⧸ T.lattice) ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AddAction.orbitRel.Quotient L ℂ)
      (Φ : PartialDiffeomorph 𝓘(ℝ, ℂ × ℂ) I' (FlatLine ψ) X ∞),
      range (zeroSection ψ) ⊆ Φ.source ∧
      (∀ x, Φ (zeroSection ψ (f x)) = T.toSmoothEmbedding x) ∧
      SmoothTwoForm.IsSymplecticMapOn (couplingForm ψ) σ Φ Φ.source := by
  let i := T.toSmoothEmbedding
  -- The area form of the torus is that of the flat torus `ℂ / L`, and so is the restriction of the
  -- coupling form to the zero section.
  obtain ⟨f, hf⟩ := T.exists_diffeomorph_mpullback_eq L hσ o hL
  have hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (zeroSection ψ ∘ f) :=
    (contMDiff_real_zeroSection ψ ∞).comp f.contMDiff
  have hgσ : SmoothForm.mpullback (zeroSection ψ ∘ f) hg (couplingForm ψ) =
      SmoothForm.mpullback i i.contMDiff σ := by
    rw [← SmoothForm.mpullback_mpullback f (zeroSection ψ) f.contMDiff
      (contMDiff_real_zeroSection ψ ∞), mpullback_zeroSection_couplingForm]
    exact hf
  -- Match the normal frame of the torus with the normal frame of the zero section.
  obtain ⟨v, hv⟩ := T.exists_isNormalFamily hσ
  obtain ⟨e, he⟩ := exists_isNormalFamily_zeroSection ψ
  have : SecondCountableTopology (FlatLine ψ) := ContinuousConstVAdd.secondCountableTopology
  obtain ⟨U₀, U₁, φ, hφ, hpull⟩ := i.exists_diffeomorph_opens_mfderiv_eq_of_isNormalFamily hσc
    hσ.isNondegenerate isSymplectic_couplingForm.isClosed hg
    ((isEmbedding_zeroSection ψ).isInducing.comp f.toHomeomorph.isInducing) hgσ (by simp) hv
    (he.comp ((contMDiff_real_zeroSection ψ ∞).mdifferentiable (by simp)) f.contMDiff)
    (by simp [hW]) (by simp [hW])
  -- Read the inverse diffeomorphism in the ambient manifolds.
  have hU₁ : Nonempty U₁ := ⟨φ ⟨i 0, (hφ 0).1⟩⟩
  refine ⟨f, φ.symm.toPartialDiffeomorph.liftOpens hU₁, ?_, fun x ↦ ?_,
    φ.symm.isSymplecticMapOn_toPartialDiffeomorph_liftOpens hU₁
      (SmoothForm.mpullback_symm_eq_of_mpullback_eq hpull)⟩
  · rintro _ ⟨q, rfl⟩
    obtain ⟨h, hφq, -⟩ := hφ (f.symm q)
    rw [PartialDiffeomorph.liftOpens_source]
    exact ⟨φ ⟨_, h⟩, by simp [Diffeomorph.toPartialDiffeomorph_toPartialEquiv],
      hφq.trans (congrArg (zeroSection ψ) (f.apply_symm_apply q))⟩
  · obtain ⟨h, hφx, -⟩ := hφ x
    refine (congrArg _ hφx.symm).trans ((PartialDiffeomorph.liftOpens_apply_coe _ _).trans ?_)
    rw [Diffeomorph.coe_toPartialDiffeomorph]
    exact congrArg Subtype.val (φ.symm_apply_apply ⟨i x, h⟩)

/-- **Installing the flat complex structure near a square-zero torus.** In the situation of
`TauCeti.NormallyFramedTorus.exists_isSymplecticMapOn_couplingForm`, let `V` be an open
neighbourhood of `T`. Then there is a `σ`-compatible almost complex structure `J'` on `X`, equal to
`J` outside `V`, for which `T` is the core of a flat tube of holonomy `ψ` contained in `V`. In
particular `J'` is integrable near `T` (`TauCeti.IsFlatTube.nijenhuis_eq_zero`). -/
theorem exists_compatible_isFlatTube (hσ : σ.Compatible J) (hσc : σ.IsClosed)
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) (ℂ ⧸ T.lattice) (Fin 2))
    (hL : |integralTopForm o (SmoothForm.mpullback T.toSmoothEmbedding
      T.toSmoothEmbedding.contMDiff σ).val| = ZLattice.covolume L)
    {V : Set X} (hV : IsOpen V) (hTV : range T.toSmoothEmbedding ⊆ V) :
    ∃ J' : SmoothAlmostComplexStructure I' X, σ.Compatible J' ∧
      (∀ x ∉ V, J'.almostComplexStructureAt x = J.almostComplexStructureAt x) ∧
      ∃ (f : (ℂ ⧸ T.lattice) ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AddAction.orbitRel.Quotient L ℂ)
        (Φ : PartialDiffeomorph 𝓘(ℝ, ℂ × ℂ) I' (FlatLine ψ) X ∞),
        IsFlatTube σ J' Φ ∧ Φ.target ⊆ V ∧
          ∀ x, Φ (zeroSection ψ (f x)) = T.toSmoothEmbedding x := by
  obtain ⟨f, Φ, hΦ, hΦT, hΦσ⟩ := T.exists_isSymplecticMapOn_couplingForm L ψ hσ hσc o hL
  -- Shrink the tube into `V`, and choose a compact neighbourhood of the zero section in it.
  let N : Set (FlatLine ψ) := Φ.source ∩ Φ ⁻¹' V
  have hN : IsOpen N := Φ.toOpenPartialHomeomorph.isOpen_inter_preimage hV
  have hzN : range (zeroSection ψ) ⊆ N := by
    rintro _ ⟨q, rfl⟩
    refine ⟨hΦ (mem_range_self q), hTV ⟨f.symm q, ?_⟩⟩
    rw [← hΦT, f.apply_symm_apply]
  have : LocallyCompactSpace (FlatLine ψ) := ChartedSpace.locallyCompactSpace (ℂ × ℂ) _
  obtain ⟨K, hK, hzK, hKN⟩ := exists_compact_between
    (isCompact_range (contMDiff_zeroSection ψ 0).continuous) hN hzN
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional I'
  obtain ⟨J', hJ', hJK, hJN⟩ := Φ.exists_compatible_mfderiv_apply_eq_of_compatible
    (ofComplexManifold (ℂ × ℂ) (FlatLine ψ)) hσ hN inter_subset_left
    (isSymplectic_couplingForm.isNondegenerate.symplecticFormAt)
    (fun p _ ↦ compatible_couplingForm.compatibleAt p)
    (fun p hp v w ↦ (hΦσ.apply hp.1 v w).trans
      (SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply _ _ _ _).symm) hK hKN
  refine ⟨J', hJ', fun x hx ↦ hJN x ?_, f, Φ.restrOpen (interior K) isOpen_interior, ⟨?_, ?_, ?_⟩,
    ?_, fun x ↦ by rw [PartialDiffeomorph.coe_restrOpen, hΦT]⟩
  · rintro ⟨p, hp, rfl⟩
    exact hx hp.2
  · rw [PartialDiffeomorph.restrOpen_source]
    exact subset_inter hΦ hzK
  · exact Φ.isSymplecticMapOn_restrOpen hΦσ isOpen_interior
  · intro p hp
    rw [PartialDiffeomorph.restrOpen_source] at hp
    rw [PartialDiffeomorph.coe_restrOpen]
    exact isPseudoholomorphicAt_iff_mfderiv.2 ⟨Φ.mdifferentiableAt (by simp) hp.1,
      hJK p (interior_subset hp.2)⟩
  · rw [PartialDiffeomorph.restrOpen_target]
    rintro x ⟨hx, hxK⟩
    have := (hKN (interior_subset hxK)).2
    rwa [mem_preimage, Φ.right_inv hx] at this

/-- **Every square-zero torus is the core of a flat tube of infinite order.** Let `T` be a normally
framed pseudoholomorphic torus in a four-manifold with a closed compatible form `σ`, and let `V` be
an open neighbourhood of `T`. After changing `J` inside `V`, among the `σ`-compatible structures,
the torus is the core of a flat tube in `V` whose holonomy has infinite order. By
`TauCeti.IsFlatTube.range_eq_of_isPseudoholomorphic` it is then the only compact pseudoholomorphic
curve in the tube. -/
theorem exists_compatible_isFlatTube_not_isOfFinOrder (hσ : σ.Compatible J) (hσc : σ.IsClosed)
    {V : Set X} (hV : IsOpen V) (hTV : range T.toSmoothEmbedding ⊆ V) :
    ∃ J' : SmoothAlmostComplexStructure I' X, σ.Compatible J' ∧
      (∀ x ∉ V, J'.almostComplexStructureAt x = J.almostComplexStructureAt x) ∧
      ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L) (ψ : AddChar L Circle)
        (Φ : PartialDiffeomorph 𝓘(ℝ, ℂ × ℂ) I' (FlatLine ψ) X ∞),
        ¬IsOfFinOrder ψ ∧ IsFlatTube σ J' Φ ∧ Φ.target ⊆ V ∧
          range (Φ ∘ zeroSection ψ) = range T.toSmoothEmbedding := by
  let o : Manifold.Orientation 𝓘(ℝ, ℂ) (ℂ ⧸ T.lattice) (Fin 2) :=
    (complexManifoldOrientation ℂ (ℂ ⧸ T.lattice)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))
  -- The area of the torus is nonzero.
  have harea := (hσ.mpullback T.toSmoothEmbedding.contMDiff T.isPseudoholomorphic fun x ↦
    T.toSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x).isNondegenerate
      |>.integralTopForm_volumeForm_ne_zero (n := 1) o
  rw [SmoothTwoForm.volumeForm_one] at harea
  obtain ⟨L, _, _, hL⟩ := ZLattice.exists_covolume_eq (E := ℂ) (abs_pos.2 harea)
    (by simp [Complex.finrank_real_complex])
  have := ZLattice.module_free ℝ L
  have : Nontrivial L := Module.nontrivial_of_finrank_pos (R := ℤ)
    (by rw [ZLattice.rank ℝ L, Complex.finrank_real_complex]; norm_num)
  obtain ⟨ψ, hψ⟩ := AddChar.exists_not_isOfFinOrder (A := L)
  obtain ⟨J', hJ', hJJ', f, Φ, hΦ, hΦV, hΦT⟩ :=
    T.exists_compatible_isFlatTube L ψ hσ hσc o hL.symm hV hTV
  refine ⟨J', hJ', hJJ', L, ‹_›, ‹_›, ψ, Φ, hψ, hΦ, hΦV, ?_⟩
  rw [← f.surjective.range_comp]
  exact congrArg range (funext hΦT)

end NormallyFramedTorus

end TauCeti
