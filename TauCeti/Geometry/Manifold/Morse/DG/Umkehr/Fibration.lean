/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.BaseChange
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Umkehr
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.DirectMap
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Identity

/-!
# The Umkehr map of a pullback of fibrations

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds, evaluated through
`θ₀ : M → Y₀` and `θ : M' → Y` over a based map `g : (Y₀, x₀) → (Y, y₀)`, as in
`TauCeti.Geometry.Manifold.Morse.DG.Umkehr`; for `Y₀ = M` and `Y = M'`, `g` is a based map homotopic
to `φ`, up to the collapse maps `θ₀` and `θ`. Let `p' ∘ k = g ∘ p` be a commutative square of maps
`p : Z → Y₀` and `p' : Z' → Y`, such as the base change `Z = Y₀ ×_Y Z'` of a Hurewicz fibration
`p'`. This file constructs the **base-induced Umkehr map** of the square

`φ_! : H_j(Z') → H_{j + dim M - dim M'}(Z)`

(`TauCeti.IsAdaptedPseudoGradient.fibrationUmkehrMap`), the map which Barraud, Damian, Humilière and
Oancea obtain from the Umkehr map of DG Morse homology with coefficients in the chains on the fibre.
Neither the total spaces nor the fibres need be manifolds: the map is constructed on the bases, from
the DG Morse Umkehr map `C(-f₁; C_*(F'_{p'})) ⟶ C(-f₀; g^* C_*(F'_{p'}))⟦dim M' - dim M⟧`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom`), and transported to the total spaces by
Brown's theorem, through `TauCeti.BrownModel.fibrationUmkehrMap`.

The data are Brown models `M₀` and `M₁` whose cocycles are the Barraud–Cornea cocycles of `-f₀` and
`-f₁` for the backward readings of the chain systems of `f₀` and `f₁`
(`TauCeti.IsAdaptedPseudoGradient.negBarraudCorneaCocycle`), the cocycles of the two complexes
above; `TauCeti.IsAdaptedPseudoGradient.morseBrownModel` constructs such models from cell chain
systems on the Latour cells. The square enters through the hypothesis that its morphism of DG local
systems `C_*(F'_p) → g^* C_*(F'_{p'})` is a quasi-isomorphism, which holds for the base change of a
Hurewicz fibration. Over path-connected `Y₀` and `Y` no further hypothesis is needed, and
`TauCeti.IsAdaptedPseudoGradient.pullbackFibrationUmkehrMap` is the Umkehr map
`H_j(Z') → H_{j + dim M - dim M'}(Y₀ ×_Y Z')` of a Hurewicz fibration `p' : Z' → Y`.

The coefficients here are the chains on the fibres themselves, without a twist by the orientation
local systems of `M` and `M'`.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `negBarraudCorneaCocycle`: the Barraud–Cornea cocycle of `-f` for the backward reading of a chain
  system of `f`.
* `rowFiniteMorseUmkehrHom`: the DG Morse Umkehr map between the row-finite twisted complexes.
* `fibrationUmkehrMap`: the Umkehr map `H_j(Z') → H_{j'}(Z)` of a square, `j' + dim M' = j + dim M`.
* `pullbackFibrationUmkehrMap`: the Umkehr map of the base change of a Hurewicz fibration.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `homologyMap_twistedCochainComplexIsoToRowFinite_hom_fibrationUmkehrMap`: under Brown's
  isomorphisms, the Umkehr map of the square is the DG Morse Umkehr map in homology.
* `fibrationUmkehrMap_naturality` and `pullbackFibrationUmkehrMap_naturality`: it is natural in maps
  of squares, and of Hurewicz fibrations over `Y`.
* `fibrationUmkehrMap_eq`: it does not depend on the continuation chain system along `φ`.
* `IsMorseSmale.fibrationUmkehrMap_id_of_augment_eq`: along the identity it is the identity.
* `fibrationUmkehrMap_comp_homologyMap_eq_smul`: in equal dimensions, if `φ_* φ_!` is multiplication
  by `r` on DG Morse homology with coefficients in the chains on the fibre, then `φ_!` followed by
  `k_*` is multiplication by `r` on `H_j(Z')`;
  `fibrationUmkehrMap_comp_homologyMap_eq_smul_of_augment_eq` gives this from conditions on the
  chains at the critical points of index `0`.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 7, 9 and 10.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Proposition 2.12).
-/

public section

noncomputable section

open Set CategoryTheory HomologicalComplex
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u

/-! ### Conjugating maps of degree zero -/

section Conjugation

/-- For cochain complexes, the two identifications of the shift by `s = 0` with the identity, the
one given degreewise and the one of a general shift, agree. -/
private theorem shiftFunctorZero'_eq {C : Type*} [Category* C] [Preadditive C] {s : ℤ}
    (hs : s = 0) : CochainComplex.shiftFunctorZero' C s hs =
      shiftFunctorZero' (CochainComplex C ℤ) s hs := by
  subst hs
  rw [shiftFunctorZero'_eq_shiftFunctorZero, CochainComplex.shiftFunctorZero_eq]

variable {R : Type*} [CommRing R] {A A' B B' : CochainComplex (ModuleCat R) ℤ} (e₁ : A ≅ A')
  (e₀ : B ≅ B') {s : ℤ} (hs : s = 0) (U : A ⟶ B⟦s⟧)

/-- If `U : A ⟶ B⟦s⟧`, with `s = 0`, is in homology a morphism `a : A ⟶ B`, then its conjugate by
isomorphisms `A ≅ A'` and `B ≅ B'` is in homology the conjugate `a'` of `a`. -/
private theorem homologyMap_conj_eq (a : A ⟶ B) (a' : A' ⟶ B') (ha : e₁.hom ≫ a' = a ≫ e₀.hom)
    (n : ℤ) (hU : homologyMap U n = homologyMap (a ≫
      (shiftFunctorZero' (CochainComplex (ModuleCat R) ℤ) s hs).inv.app B) n) :
    homologyMap (e₁.inv ≫ U ≫ e₀.hom⟦s⟧') n = homologyMap (a' ≫
      (shiftFunctorZero' (CochainComplex (ModuleCat R) ℤ) s hs).inv.app B') n := by
  rw [homologyMap_comp, homologyMap_comp, hU, ← homologyMap_comp, ← homologyMap_comp]
  congr 1
  rw [Iso.inv_comp_eq, reassoc_of% ha, Category.assoc]
  exact congrArg (a ≫ ·) ((shiftFunctorZero' _ s hs).inv.naturality e₀.hom).symm

/-- If `U : A ⟶ B⟦s⟧`, with `s = 0`, followed by `d : B ⟶ A` is multiplication by `r` in homology,
then so is the conjugate of `U` by isomorphisms `A ≅ A'` and `B ≅ B'` followed by that of `d`. -/
private theorem homologyMap_conj_comp_eq_smul (d : B ⟶ A) (d' : B' ⟶ A')
    (hd : d ≫ e₁.hom = e₀.hom ≫ d') (r : R) (n : ℤ)
    (hr : homologyMap (U ≫ (CochainComplex.shiftFunctorZero' (ModuleCat R) s hs).hom.app B ≫ d) n =
      r • 𝟙 _) :
    homologyMap ((e₁.inv ≫ U ≫ e₀.hom⟦s⟧') ≫
      (shiftFunctorZero' (CochainComplex (ModuleCat R) ℤ) s hs).hom.app B' ≫ d') n = r • 𝟙 _ := by
  have h : (e₁.inv ≫ U ≫ e₀.hom⟦s⟧') ≫
      (shiftFunctorZero' (CochainComplex (ModuleCat R) ℤ) s hs).hom.app B' ≫ d' =
      e₁.inv ≫ (U ≫ (CochainComplex.shiftFunctorZero' (ModuleCat R) s hs).hom.app B ≫ d) ≫
        e₁.hom := by
    rw [shiftFunctorZero'_eq]
    simp only [Category.assoc, hd]
    exact congrArg (e₁.inv ≫ U ≫ ·) ((shiftFunctorZero' _ s hs).hom.naturality_assoc e₀.hom d')
  rw [h, homologyMap_comp, homologyMap_comp, hr, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, ← homologyMap_comp, e₁.inv_hom_id, homologyMap_id]

end Conjugation

/-! ### The Umkehr map between the row-finite complexes -/

section Cocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*} [Countable ι]
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [Fintype (criticalPoints 𝓘(ℝ, E) (-f))]

/-- The **Barraud–Cornea cocycle of `-f` for the backward chain system**: the twisting cocycle over
the chains on the Moore loops of `(Y, y₀)` which the backward reading
`negMorseTwistingChainSystem S` of a twisting chain system `S` of `f` gives on the critical points
of `-f`. Its twisted complexes are the DG Morse complexes between which the Umkehr map
`dgMorseComplexUmkehrHom` runs. -/
abbrev negBarraudCorneaCocycle
    (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R) :
    TwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) (criticalPoints 𝓘(ℝ, E) (-f))
      (fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) (-f) x : ℤ)) :=
  (hX.neg hf).barraudCorneaCocycle hf.neg
    (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
      (Set.equivOfEq criticalPoints_neg x) y :
      Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
    (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
    (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseTwistingChainSystem hf hc S)

end Cocycle

section Umkehr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y₀ : Type u} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type u} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)

/-- **The Umkehr map between the row-finite twisted complexes**: the DG Morse Umkehr map
`dgMorseComplexUmkehrHom` read through the identifications
`TwistingCocycle.twistedCochainComplexIsoToRowFinite` of the DG Morse complexes of `-f₁` and `-f₀`
with the row-finite twisted complexes of their Barraud–Cornea cocycles, the form of the complexes in
which Brown's theorem is stated. -/
def rowFiniteMorseUmkehrHom (𝓕 : DGLocalSystem.{u} Y y₀ R) :
    (hX₁.negBarraudCorneaCocycle hf₁ hc₁ hdense₁ hθ S₁).toRowFinite.coefficientCochainComplex
        𝓕.isDGRightModule ⟶
      ((hX₀.negBarraudCorneaCocycle hf₀ hc₀ hdense₀ hθ₀ S₀).toRowFinite.coefficientCochainComplex
        ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule)⟦(Module.finrank ℝ E' : ℤ) -
          Module.finrank ℝ E⟧ :=
  ((hX₁.negBarraudCorneaCocycle hf₁ hc₁ hdense₁ hθ S₁).twistedCochainComplexIsoToRowFinite
      𝓕.isDGRightModule).inv ≫
    hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
      𝓕 ≫
    ((hX₀.negBarraudCorneaCocycle hf₀ hc₀ hdense₀ hθ₀ S₀).twistedCochainComplexIsoToRowFinite
      ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule).hom⟦(Module.finrank ℝ E' : ℤ) -
        Module.finrank ℝ E⟧'

/-- The Umkehr map between the row-finite twisted complexes is the conjugate of the DG Morse Umkehr
map by the identifications with the DG Morse complexes. -/
theorem rowFiniteMorseUmkehrHom_def (𝓕 : DGLocalSystem.{u} Y y₀ R) :
    hX₀.rowFiniteMorseUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
        𝓕 =
      ((hX₁.negBarraudCorneaCocycle hf₁ hc₁ hdense₁ hθ S₁).twistedCochainComplexIsoToRowFinite
          𝓕.isDGRightModule).inv ≫
        hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T 𝓕 ≫
        ((hX₀.negBarraudCorneaCocycle hf₀ hc₀ hdense₀ hθ₀ S₀).twistedCochainComplexIsoToRowFinite
          ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule).hom⟦(Module.finrank ℝ E' : ℤ) -
            Module.finrank ℝ E⟧' :=
  (rfl)

/-- **The Umkehr map between the row-finite twisted complexes is natural in the coefficients**: it
commutes with the coefficient maps of a morphism `ψ : 𝓕 ⟶ 𝓖` of DG local systems and of its pullback
`g^* ψ`. -/
@[reassoc]
theorem coefficientCochainComplexMap_comp_rowFiniteMorseUmkehrHom {𝓕 𝓖 : DGLocalSystem.{u} Y y₀ R}
    (ψ : 𝓕 ⟶ 𝓖) :
    (hX₁.negBarraudCorneaCocycle hf₁ hc₁ hdense₁ hθ S₁).toRowFinite.coefficientCochainComplexMap
        _ _ ψ ≫
      hX₀.rowFiniteMorseUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T 𝓖 =
    hX₀.rowFiniteMorseUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
        𝓕 ≫
      ((hX₀.negBarraudCorneaCocycle hf₀ hc₀ hdense₀ hθ₀ S₀).toRowFinite.coefficientCochainComplexMap
        _ _ ((DGLocalSystem.pullback R g hg).map ψ))⟦(Module.finrank ℝ E' : ℤ) -
          Module.finrank ℝ E⟧' := by
  have h1 := (hX₁.negBarraudCorneaCocycle hf₁ hc₁ hdense₁ hθ S₁)
    |>.twistedCochainComplexIsoToRowFinite_hom_coefficientCochainComplexMap
      𝓕.isDGRightModule 𝓖.isDGRightModule ψ
  have h0 := (hX₀.negBarraudCorneaCocycle hf₀ hc₀ hdense₀ hθ₀ S₀)
    |>.twistedCochainComplexIsoToRowFinite_hom_coefficientCochainComplexMap
      ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule
      ((DGLocalSystem.pullback R g hg).obj 𝓖).isDGRightModule
      ((DGLocalSystem.pullback R g hg).map ψ)
  have hU := hX₀.dgMorseComplexUmkehrHom_naturality φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
    hθφ hθ g hg H Tm T ψ
  rw [rowFiniteMorseUmkehrHom_def, rowFiniteMorseUmkehrHom_def]
  -- The middle square is stated through the DG Morse complexes, the outer ones through the twisted
  -- complexes they unfold to, so the squares are pasted as terms.
  exact (CommSq.horiz_comp (CommSq.horiz_inv (CommSq.mk h1))
    (CommSq.horiz_comp (CommSq.mk hU.symm) ((shiftFunctor _ _).map_commSq (CommSq.mk h0)))).w.symm

/-! ### The Umkehr map on total spaces -/

section TotalSpace

variable {K₀ K₁ : Type*} {Z Z' : Type u} [TopologicalSpace Z] [TopologicalSpace Z'] {p : C(Z, Y₀)}
  {p' : C(Z', Y)}
  {M₀ : BrownModel Y₀ x₀ K₀ R (criticalPoints 𝓘(ℝ, E) (-f₀))
    (fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) (-f₀) x : ℤ))}
  {M₁ : BrownModel Y y₀ K₁ R (criticalPoints 𝓘(ℝ, E') (-f₁))
    (fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E') (-f₁) x : ℤ))}
  (hM₀ : M₀.cocycle = (hX₀.negBarraudCorneaCocycle hf₀ hc₀ hdense₀ hθ₀ S₀).toRowFinite)
  (hM₁ : M₁.cocycle = (hX₁.negBarraudCorneaCocycle hf₁ hc₁ hdense₁ hθ S₁).toRowFinite)
  [QuasiIso (M₀.projFibrationComparisonCochainMap p)]
  [QuasiIso (M₁.projFibrationComparisonCochainMap p')]
  {k : C(Z, Z')} {hsq : p'.comp k = g.comp p}
  (hk : DGRightModuleCat.IsQuasiIso (fibrationLocalSystemSquareMap R k g hsq hg))
  (j j' : ℕ) (hj : j' + Module.finrank ℝ E' = j + Module.finrank ℝ E)

/-- **The base-induced Umkehr map of a square of fibrations**, `φ_! : H_j(Z') → H_{j'}(Z)` with
`j' = j + dim M - dim M'`. Let `p' ∘ k = g ∘ p` be a commutative square whose morphism of DG local
systems `C_*(F'_p) → g^* C_*(F'_{p'})` is a quasi-isomorphism, as for the base change of a Hurewicz
fibration `p'`, and let `M₀` and `M₁` be Brown models with the Barraud–Cornea cocycles of `-f₀` and
`-f₁`. This is the map which the DG Morse Umkehr map `dgMorseComplexUmkehrHom` along `φ`, with
coefficients in the chains `C_*(F'_{p'})` on the fibre, induces under Brown's isomorphisms
`H(M'; C_*(F'_{p'})) ≅ H_j(Z')` and `H(M; g^* C_*(F'_{p'})) ≅ H_{j'}(Z)`. -/
def fibrationUmkehrMap :
    ((normalizedCubicalChainComplex R).obj (TopCat.of Z')).homology j ⟶
      ((normalizedCubicalChainComplex R).obj (TopCat.of Z)).homology j' :=
  BrownModel.fibrationUmkehrMap hM₀ hM₁ hk
    (hX₀.rowFiniteMorseUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
      (fibrationLocalSystem R p' y₀)) j j' (by omega)

/-- The Umkehr map of a square is the map on total spaces of the Umkehr map between the row-finite
twisted complexes. -/
theorem fibrationUmkehrMap_def :
    hX₀.fibrationUmkehrMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hM₀
        hM₁ hk j j' hj =
      BrownModel.fibrationUmkehrMap hM₀ hM₁ hk
        (hX₀.rowFiniteMorseUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T (fibrationLocalSystem R p' y₀)) j j' (by omega) :=
  (rfl)

/-- **The square which characterizes the base-induced Umkehr map**: under the identifications of the
DG Morse complexes with the row-finite twisted complexes and Brown's isomorphisms, the Umkehr map
`H_j(Z') → H_{j'}(Z)` is the DG Morse Umkehr map in homology, with coefficients in the chains on the
fibre. -/
@[reassoc]
theorem homologyMap_twistedCochainComplexIsoToRowFinite_hom_fibrationUmkehrMap :
    homologyMap ((hX₁.negBarraudCorneaCocycle hf₁ hc₁ hdense₁ hθ
          S₁).twistedCochainComplexIsoToRowFinite
            (fibrationLocalSystem R p' y₀).isDGRightModule).hom (-j) ≫
      (BrownModel.fibrationHomologyIsoOfCocycleEq hM₁ p' j).hom ≫
      hX₀.fibrationUmkehrMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hM₀
        hM₁ hk j j' hj =
    (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap
        (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T (fibrationLocalSystem R p' y₀)) (-j) (-j') (by omega) ≫
      homologyMap ((hX₀.negBarraudCorneaCocycle hf₀ hc₀ hdense₀ hθ₀
          S₀).twistedCochainComplexIsoToRowFinite ((DGLocalSystem.pullback R g hg).obj
            (fibrationLocalSystem R p' y₀)).isDGRightModule).hom (-j') ≫
        (BrownModel.squareFibrationHomologyIso hM₀ hk j').hom := by
  rw [fibrationUmkehrMap_def, BrownModel.fibrationHomologyIsoOfCocycleEq_hom_fibrationUmkehrMap]
  refine (Category.assoc _ _ _).symm.trans ((eq_whisker ?_ _).trans (Category.assoc _ _ _))
  refine ((homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap_comp' _ _ _ _ _).symm.trans
    (Eq.trans ?_ ((homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap_comp _ _ _ _ _))
  rw [rowFiniteMorseUmkehrHom_def]
  exact congrArg (fun u ↦ (homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftMap u
    (-j : ℤ) (-j' : ℤ) (by omega)) (Iso.hom_inv_id_assoc _ _)

/-- **The base-induced Umkehr map is natural in maps of fibrations**
(Barraud–Damian–Humilière–Oancea, Proposition 2.12): for a map of squares over `g`, given by
`l : Z → W` over `Y₀` and `l' : Z' → W'` over `Y`, the Umkehr maps of the two squares commute with
`l'_*` and `l_*`. -/
@[reassoc]
theorem fibrationUmkehrMap_naturality {W W' : Type u} [TopologicalSpace W] [TopologicalSpace W']
    {q : C(W, Y₀)} {q' : C(W', Y)} [QuasiIso (M₀.projFibrationComparisonCochainMap q)]
    [QuasiIso (M₁.projFibrationComparisonCochainMap q')] {h : C(W, W')}
    {hsq' : q'.comp h = g.comp q}
    (hh : DGRightModuleCat.IsQuasiIso (fibrationLocalSystemSquareMap R h g hsq' hg))
    (l : C(Z, W)) (hl : q.comp l = p) (l' : C(Z', W')) (hl' : q'.comp l' = p')
    (hll' : h.comp l = l'.comp k) :
    homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom l')) j ≫
        hX₀.fibrationUmkehrMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
          hM₀ hM₁ hh j j' hj =
      hX₀.fibrationUmkehrMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hM₀
          hM₁ hk j j' hj ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom l)) j' := by
  rw [fibrationUmkehrMap_def, fibrationUmkehrMap_def]
  exact BrownModel.fibrationUmkehrMap_naturality hM₀ hM₁ hk _ j j' _ hh l hl l' hl' hll' _
    (hX₀.coefficientCochainComplexMap_comp_rowFiniteMorseUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T (fibrationLocalSystemMap R l' hl'))

/-- **The base-induced Umkehr map does not depend on the continuation chain system**: two
continuation chain systems along `φ`, joined by a parametrized chain system on the constant homotopy
at `φ`, give the same map `H_j(Z') → H_{j'}(Z)`. -/
theorem fibrationUmkehrMap_eq {T' : ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁}
    (η : ParametrizedChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseParametrizedSpaceSourceComp (φ.comp ContinuousMap.snd) hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseParametrizedSpaceTargetComp (φ.comp ContinuousMap.snd) hX₁ hf₁ hc₁ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseParametrizedSpaceIncl (φ.comp ContinuousMap.snd) hX₁ hf₁ c₀ c₁ 0 x y)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseParametrizedSpaceIncl (φ.comp ContinuousMap.snd) hX₁ hf₁ c₀ c₁ 1 x y) T T') :
    hX₀.fibrationUmkehrMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T' hM₀
        hM₁ hk j j' hj =
      hX₀.fibrationUmkehrMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hM₀
        hM₁ hk j j' hj := by
  rw [fibrationUmkehrMap_def, fibrationUmkehrMap_def]
  refine BrownModel.fibrationUmkehrMap_congr hM₀ hM₁ hk j j' _ ?_
  have hη := hX₀.homologyMap_dgMorseComplexUmkehrHom_eq φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
    hθ₀ hθφ hθ g hg H Tm η (fibrationLocalSystem R p' y₀) (-j)
  rw [rowFiniteMorseUmkehrHom_def, rowFiniteMorseUmkehrHom_def]
  exact (homologyMap_comp _ _ _).trans ((whisker_eq _ ((homologyMap_comp _ _ _).trans
    ((eq_whisker hη _).trans (homologyMap_comp _ _ _).symm))).trans (homologyMap_comp _ _ _).symm)

end TotalSpace

end Umkehr

/-! ### Strict pullbacks of Hurewicz fibrations -/

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]
  (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y₀ : Type} [TopologicalSpace Y₀] [PathConnectedSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  {K₀ K₁ : Type*} {Z' W' : Type} [TopologicalSpace Z'] [TopologicalSpace W']
  {M₀ : BrownModel Y₀ x₀ K₀ R (criticalPoints 𝓘(ℝ, E) (-f₀))
    (fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) (-f₀) x : ℤ))}
  {M₁ : BrownModel Y y₀ K₁ R (criticalPoints 𝓘(ℝ, E') (-f₁))
    (fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E') (-f₁) x : ℤ))}
  (hM₀ : M₀.cocycle = (hX₀.negBarraudCorneaCocycle hf₀ hc₀ hdense₀ hθ₀ S₀).toRowFinite)
  (hM₁ : M₁.cocycle = (hX₁.negBarraudCorneaCocycle hf₁ hc₁ hdense₁ hθ S₁).toRowFinite)
  {p' : C(Z', Y)} (hp' : IsHurewiczFibration.{0} p')
  (j j' : ℕ) (hj : j' + Module.finrank ℝ E' = j + Module.finrank ℝ E)

/-- **The Umkehr map of the pullback of a Hurewicz fibration** `p' : Z' → Y` along `g : Y₀ → Y`, for
path-connected `Y₀` and `Y`: the map `H_j(Z') → H_{j'}(Y₀ ×_Y Z')`, `j' = j + dim M - dim M'`, which
is the Umkehr map `fibrationUmkehrMap` of the base change square. -/
def pullbackFibrationUmkehrMap :
    ((normalizedCubicalChainComplex R).obj (TopCat.of Z')).homology j ⟶
      ((normalizedCubicalChainComplex R).obj
        (TopCat.of {x : Y₀ × Z' // g x.1 = p' x.2})).homology j' :=
  hX₀.fibrationUmkehrMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hM₀ hM₁
    (isQuasiIso_fibrationLocalSystemPullbackSndMap hp' g hg) j j' hj

/-- The Umkehr map of the pullback of a Hurewicz fibration is that of the base change square. -/
theorem pullbackFibrationUmkehrMap_def :
    hX₀.pullbackFibrationUmkehrMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T hM₀ hM₁ hp' j j' hj =
      hX₀.fibrationUmkehrMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hM₀
        hM₁ (isQuasiIso_fibrationLocalSystemPullbackSndMap hp' g hg) j j' hj :=
  (rfl)

/-- **Naturality in the Hurewicz fibration**: for a map `l' : Z' → W'` over `Y` between Hurewicz
fibrations, the Umkehr maps of the pullbacks along `g` commute with `l'_*` and with the map induced
by `Y₀ ×_Y Z' → Y₀ ×_Y W'`, `(y, z) ↦ (y, l' z)`. -/
@[reassoc]
theorem pullbackFibrationUmkehrMap_naturality {q' : C(W', Y)} (hq' : IsHurewiczFibration.{0} q')
    (l' : C(Z', W')) (hl' : q'.comp l' = p') :
    homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom l')) j ≫
        hX₀.pullbackFibrationUmkehrMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T hM₀ hM₁ hq' j j' hj =
      hX₀.pullbackFibrationUmkehrMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T hM₀ hM₁ hp' j j' hj ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom
          (⟨fun x ↦ ⟨(x.val.1, l' x.val.2),
              x.property.trans (DFunLike.congr_fun hl' x.val.2).symm⟩,
            by fun_prop⟩ :
            C({x : Y₀ × Z' // g x.1 = p' x.2}, {x : Y₀ × W' // g x.1 = q' x.2})))) j' := by
  rw [pullbackFibrationUmkehrMap_def, pullbackFibrationUmkehrMap_def]
  exact hX₀.fibrationUmkehrMap_naturality φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
    hg H Tm T hM₀ hM₁ _ j j' hj _ _ rfl l' hl' rfl

end Pullback

/-! ### The identity law -/

namespace IsMorseSmale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type} [Countable ι]
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {c : ι → ℝ}
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [Fintype (criticalPoints 𝓘(ℝ, E) (-f))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  (H : ((ContinuousMap.id Y).comp θ).Homotopy (θ.comp (ContinuousMap.id M)))
  (Tm : S.MarkedHomotopy
    (hX.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf hdense hc))
  (T : ContinuationChainSystem
    (fun (x y z : criticalPoints 𝓘(ℝ, E) f) ↦
      hX.morseContinuationSpaceSourceComp (ContinuousMap.id M) hX hf hc x y z)
    (fun (x y z : criticalPoints 𝓘(ℝ, E) f) ↦
      hX.morseContinuationSpaceTargetComp (ContinuousMap.id M) hX hf hc x y z) S S)
  (K : Type) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)
  (hε : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) u =
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
            (pathFromChainAugmentationHom Y y₀ K R ∘
              Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) u' +
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)

include K Γ hε in
/-- **The base-induced Umkehr map along the identity is the identity, over any ring.** Let the DG
Morse complex of `f` with coefficients in the loop chains be a Brown model, through a cell chain
system `Γ` on the Latour cells, and suppose that at every critical point `x` of index `0` the chain
of the Latour cell of `x` has the augmentation `∑ r, ε(T(x, r)) ε(Γ(r))`. Then, for the identity
square of a map `p : Z → Y`, the Umkehr map along the identity of `M` and of `Y` is the identity of
`H_j(Z)`. This is `homologyMap_dgMorseComplexUmkehrHom_id_of_augment_eq` on total spaces. -/
theorem fibrationUmkehrMap_id_of_augment_eq
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = 0 →
      NormalizedCubicalChain.augment _ R (Γ.chain x 0) =
        ∑ r, NormalizedCubicalChain.augment _ R (T.chain x r 0) *
          NormalizedCubicalChain.augment _ R (Γ.chain r 0))
    {K₀ : Type*} {Z : Type} [TopologicalSpace Z] {p : C(Z, Y)}
    {M₀ : BrownModel Y y₀ K₀ R (criticalPoints 𝓘(ℝ, E) (-f))
      (fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) (-f) x : ℤ))}
    (hM₀ : M₀.cocycle = (hX.negBarraudCorneaCocycle hf hc hdense hθ S).toRowFinite)
    [QuasiIso (M₀.projFibrationComparisonCochainMap p)]
    (hk : DGRightModuleCat.IsQuasiIso (fibrationLocalSystemSquareMap R (.id Z) (.id Y)
      (p := p) (p' := p) (by rw [ContinuousMap.comp_id, ContinuousMap.id_comp])
      (ContinuousMap.id_apply y₀))) (j : ℕ) :
    hX.fibrationUmkehrMap (ContinuousMap.id M) hX h h hf hf hc hc hdense hdense hθ hθ hθ
        (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) H Tm T hM₀ hM₀ hk j j rfl = 𝟙 _ := by
  rw [fibrationUmkehrMap_def (hθφ := hθ)]
  refine BrownModel.fibrationUmkehrMap_id hM₀ hk (sub_self _) _ j ?_
  rw [rowFiniteMorseUmkehrHom_def (hθφ := hθ)]
  exact homologyMap_conj_eq _ _ (sub_self _) _ _ _
    ((hX.negBarraudCorneaCocycle hf hc hdense hθ S)
      |>.twistedCochainComplexIsoToRowFinite_hom_coefficientCochainComplexMap _ _
        ((DGLocalSystem.pullbackId R).inv.app (fibrationLocalSystem R p y₀))) (-j)
    (homologyMap_dgMorseComplexUmkehrHom_id_of_augment_eq h hf hc hdense hθ H Tm T K Γ hε hnorm
      (fibrationLocalSystem R p y₀) (-j))

end IsMorseSmale

/-! ### The transfer law in equal dimensions -/

section Transfer

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type} [Countable ι]
  (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y₀ : Type} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (Tm' : (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀).MarkedHomotopy
    ((hX₀.neg hf₀).length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀.neg
      (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
        (Set.equivOfEq criticalPoints_neg x) y :
        Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
      (neg_apply_ne_of_forall_criticalPoints_ne hc₀)))
  (T' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) (-f₀)) (z : criticalPoints 𝓘(ℝ, E') (-f₁)) ↦
      (hX₀.neg hf₀).morseContinuationSpaceSourceComp φ (hX₁.neg hf₁) hf₁.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₀) x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) (-f₀)) (y z : criticalPoints 𝓘(ℝ, E') (-f₁)) ↦
      (hX₀.neg hf₀).morseContinuationSpaceTargetComp φ (hX₁.neg hf₁) hf₁.neg
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) x y z)
    (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁))
  {K : Type*} {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] {p : C(Z, Y₀)}
  {p' : C(Z', Y)}
  {M₀ : BrownModel Y₀ x₀ K R (criticalPoints 𝓘(ℝ, E) (-f₀))
    (fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E) (-f₀) x : ℤ))}
  {M₁ : BrownModel Y y₀ K R (criticalPoints 𝓘(ℝ, E') (-f₁))
    (fun x ↦ (manifoldMorseIndex 𝓘(ℝ, E') (-f₁) x : ℤ))}
  (hM₀ : M₀.cocycle = (hX₀.negBarraudCorneaCocycle hf₀ hc₀ hdense₀ hθ₀ S₀).toRowFinite)
  (hM₁ : M₁.cocycle = (hX₁.negBarraudCorneaCocycle hf₁ hc₁ hdense₁ hθ S₁).toRowFinite)
  [QuasiIso (M₀.projFibrationComparisonCochainMap p)]
  [QuasiIso (M₁.projFibrationComparisonCochainMap p')]
  {k : C(Z, Z')} {hsq : p'.comp k = g.comp p}
  (hk : DGRightModuleCat.IsQuasiIso (fibrationLocalSystemSquareMap R k g hsq hg)) (j : ℕ)

/-- The row-finite continuation cocycle of the DG Morse direct map along `φ` from `-f₀` to `-f₁`,
for the backward chain systems. -/
private abbrev negDirectCocycle :=
  (hX₀.neg hf₀).rowFiniteMorseDirectCocycle φ (hX₁.neg hf₁) (h₀.neg hf₀) (h₁.neg hf₁) hf₀.neg
    hf₁.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
    (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
    (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
      (Set.equivOfEq criticalPoints_neg x) y :
      Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
    (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
      (Set.equivOfEq criticalPoints_neg x) y :
      Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
    (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
    (fun x ↦ (hθφ (Set.equivOfEq criticalPoints_neg x) : θ (φ x) = y₀))
    (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) g hg H Tm' T'

/-- **The transfer law for the base-induced Umkehr map.** For manifolds of the same dimension,
suppose that the Umkehr map `φ_!` followed by the direct map `φ_*` of `-f₀` and `-f₁` is
multiplication by `r` on DG Morse homology with coefficients in the chains on the fibre of `p'`; for
`r` the degree of `φ`, this is the conclusion `φ_* φ_! = r · Id` of
`homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul_of_augment_eq` over any
ring, and of its corollary for the mod 2 degree in the namespace `IsMorseSmaleMap`. Suppose also
that the chains of `T'` satisfy the condition `hε` on augmentations at the critical points of index
`0` of `-f₀`, under which direct maps are maps of total spaces. Then the Umkehr map
`H_j(Z') → H_j(Z)` followed by `k_* : H_j(Z) → H_j(Z')` is multiplication by `r`. -/
theorem fibrationUmkehrMap_comp_homologyMap_eq_smul
    (hn : Module.finrank ℝ E = Module.finrank ℝ E')
    (hε : ∀ x : criticalPoints 𝓘(ℝ, E) (-f₀), manifoldMorseIndex 𝓘(ℝ, E) (-f₀) x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom Y₀ x₀) K R (M₀.comparison x) =
        ∑ w, NormalizedCubicalChain.augment _ R (T'.chain x w 0) *
          cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R (M₁.comparison w))
    (r : R)
    (hr : homologyMap (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
        hθφ hθ g hg H Tm T (fibrationLocalSystem R p' y₀) ≫
      (CochainComplex.shiftFunctorZero' (ModuleCat R)
        ((Module.finrank ℝ E' : ℤ) - Module.finrank ℝ E) (by rw [hn, sub_self])).hom.app _ ≫
      (hX₀.neg hf₀).dgMorseComplexDirectHom φ (hX₁.neg hf₁) (h₀.neg hf₀) (h₁.neg hf₁) hf₀.neg
        hf₁.neg (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
        (fun x ↦ (hθφ (Set.equivOfEq criticalPoints_neg x) : θ (φ x) = y₀))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀)) g hg H Tm' T'
        (fibrationLocalSystem R p' y₀)) (-j) = r • 𝟙 _) :
    hX₀.fibrationUmkehrMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hM₀
        hM₁ hk j j (by rw [hn]) ≫
      homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom k)) j = r • 𝟙 _ := by
  rw [fibrationUmkehrMap_def]
  refine BrownModel.fibrationUmkehrMap_comp_homologyMap_eq_smul hM₀ hM₁ hk _ j
    (by rw [hn, sub_self]) ((hX₀.negDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
      hθφ hθ g hg H Tm' T').directMap (fibrationLocalSystem R p' y₀))
    (BrownModel.homologyMap_directMap_fibrationHomologyIsoOfCocycleEq_hom_of_augmentation_eq hM₀ hM₁
      _ (fun x hx ↦ ?_) k hsq j) r ?_
  · -- The entries of the direct cocycle have the augmentations of the chains of `T'`.
    rw [hε x (by exact_mod_cast hx), Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ _ (by simp), map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [cubicalChainModuleAugmentation_smul, ← loopChainAugmentation_def]
    exact congrArg (· * _) (((congrArg _ (rowFiniteMorseDirectCocycle_ν ..)).trans
      ((loopChainAugmentation_morseDirectCocycle_ν ..).trans
        (loopChainAugmentation_morseContinuationCocycle_ν ..))).symm)
  · -- Conjugate `hr` by the identification with the row-finite twisted complex.
    rw [rowFiniteMorseUmkehrHom_def]
    exact homologyMap_conj_comp_eq_smul _ _ _ _ _ _ ((hX₀.neg
      hf₀).dgMorseComplexDirectHom_twistedCochainComplexIsoToRowFinite_hom φ (hX₁.neg hf₁) _ _ _ _ _
        _ _ _ _ _ _ g hg H Tm' T' (fibrationLocalSystem R p' y₀)) r (-j) hr

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f₀))] in
/-- **The transfer law from the chains at the points of index `0`, over any ring.** For manifolds of
the same dimension, let `M₀` and `M₁` be the Brown models of `-f₀` and `-f₁` given by cell chain
systems `Γ₀` and `Γ₁` on the Latour cells. Suppose that the chains satisfy
`ε(Γ₀(x)) = ∑ w, ε(T'(x, w)) ε(Γ₁(w))` at the critical points `x` of index `0` of `-f₀`, and
`∑ w, (∑ x, ε(T(x, z)) ε(T'(x, w))) ε(Γ₁(w)) = r ε(Γ₁(z))` at the critical points `z` of index `0`
of `-f₁`. Then the Umkehr map `H_j(Z') → H_j(Z)` followed by `k_*` is multiplication by `r`. -/
theorem fibrationUmkehrMap_comp_homologyMap_eq_smul_of_augment_eq
    (Γ₀ : CellChainSystem ((hX₀.neg hf₀).morseLatourCellComp
      (neg_apply_ne_of_forall_criticalPoints_ne hc₀)) (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀))
    (hε₀ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₀ x₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y₀ x₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y₀ x₀) R)
          ((hX₀.neg hf₀).barraudCorneaCocycle hf₀.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
            (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
            (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).toRowFinite.m u = 0 →
        Finsupp.linearCombination (loopChainAlgebra Y₀ x₀ R)
            (pathFromChainAugmentationHom Y₀ x₀ K R ∘
              Γ₀.evaluatedChain ((hX₀.neg hf₀).morseCellEvaluation (h₀.neg hf₀) hf₀.neg
                (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
                (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
                  (Set.equivOfEq criticalPoints_neg x) y :
                  Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
                (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))) K) u =
          (loopChainAugmentation Y₀ x₀ R).bimoduleDifferential w →
        ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y₀ x₀ R)
            (𝒜 := cubicalChainGrading (MooreLoopSpace Y₀ x₀) R)
            (d := cubicalChainDifferential (MooreLoopSpace Y₀ x₀) R)
            ((hX₀.neg hf₀).barraudCorneaCocycle hf₀.neg
              (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
                (Set.equivOfEq criticalPoints_neg x) y :
                Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
              (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
              (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
              (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)).toRowFinite.m u' = u ∧
          Finsupp.linearCombination (loopChainAlgebra Y₀ x₀ R)
              (pathFromChainAugmentationHom Y₀ x₀ K R ∘
                Γ₀.evaluatedChain ((hX₀.neg hf₀).morseCellEvaluation (h₀.neg hf₀) hf₀.neg
                  (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
                  (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
                    (Set.equivOfEq criticalPoints_neg x) y :
                    Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
                  (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))) K) u' +
            (loopChainAugmentation Y₀ x₀ R).bimoduleDifferential w' = w)
    (Γ₁ : CellChainSystem ((hX₁.neg hf₁).morseLatourCellComp
      (neg_apply_ne_of_forall_criticalPoints_ne hc₁)) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁))
    (hε₁ : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          ((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
            (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
              (Set.equivOfEq criticalPoints_neg x) y :
              Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
            (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
            (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
            (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).toRowFinite.m u = 0 →
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
            (pathFromChainAugmentationHom Y y₀ K R ∘
              Γ₁.evaluatedChain ((hX₁.neg hf₁).morseCellEvaluation (h₁.neg hf₁) hf₁.neg
                (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
                (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
                  (Set.equivOfEq criticalPoints_neg x) y :
                  Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
                (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))) K) u =
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
        ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
            (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
            (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
            ((hX₁.neg hf₁).barraudCorneaCocycle hf₁.neg
              (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
                (Set.equivOfEq criticalPoints_neg x) y :
                Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
              (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
              (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
              (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)).toRowFinite.m u' = u ∧
          Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
              (pathFromChainAugmentationHom Y y₀ K R ∘
                Γ₁.evaluatedChain ((hX₁.neg hf₁).morseCellEvaluation (h₁.neg hf₁) hf₁.neg
                  (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
                  (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
                    (Set.equivOfEq criticalPoints_neg x) y :
                    Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
                  (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))) K) u' +
            (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)
    [QuasiIso (((hX₀.neg hf₀).morseBrownModel (h₀.neg hf₀) hf₀.neg _ _ _ K Γ₀
      hε₀).projFibrationComparisonCochainMap p)]
    [QuasiIso (((hX₁.neg hf₁).morseBrownModel (h₁.neg hf₁) hf₁.neg _ _ _ K Γ₁
      hε₁).projFibrationComparisonCochainMap p')]
    (hn : Module.finrank ℝ E = Module.finrank ℝ E')
    (hnorm : ∀ x : criticalPoints 𝓘(ℝ, E) (-f₀), manifoldMorseIndex 𝓘(ℝ, E) (-f₀) x = 0 →
      NormalizedCubicalChain.augment _ R (Γ₀.chain x 0) =
        ∑ w, NormalizedCubicalChain.augment _ R (T'.chain x w 0) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain w 0))
    (r : R)
    (hr : ∀ z : criticalPoints 𝓘(ℝ, E') (-f₁), manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = 0 →
      ∑ w, (∑ x, NormalizedCubicalChain.augment _ R
          (T.chain (Set.equivOfEq criticalPoints_neg x) (Set.equivOfEq criticalPoints_neg z) 0) *
            NormalizedCubicalChain.augment _ R (T'.chain x w 0)) *
          NormalizedCubicalChain.augment _ R (Γ₁.chain w 0) =
        r * NormalizedCubicalChain.augment _ R (Γ₁.chain z 0)) :
    hX₀.fibrationUmkehrMap φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T
        ((hX₀.neg hf₀).morseBrownModel_cocycle (h₀.neg hf₀) hf₀.neg _ _ _ K Γ₀ hε₀)
        ((hX₁.neg hf₁).morseBrownModel_cocycle (h₁.neg hf₁) hf₁.neg _ _ _ K Γ₁ hε₁)
        hk j j (by rw [hn]) ≫
      homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom k)) j = r • 𝟙 _ := by
  classical
  obtain ⟨Tm'⟩ := TwistingChainSystem.nonempty_markedHomotopy
    (hl := (hX₀.neg hf₀).length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp
      hf₀.neg (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
        (Set.equivOfEq criticalPoints_neg x) y :
        Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
      (neg_apply_ne_of_forall_criticalPoints_ne hc₀)) (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀)
    ((hX₀.neg hf₀).morseBrokenTrajectorySpaceComp_assoc
      (neg_apply_ne_of_forall_criticalPoints_ne hc₀))
  refine hX₀.fibrationUmkehrMap_comp_homologyMap_eq_smul φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
    hθ₀ hθφ hθ g hg H Tm T Tm' T' _ _ hk j hn (fun x hx ↦ ?_) r
    (homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul_of_augment_eq hX₀ φ
      hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T Tm' T' K Γ₁ hε₁ hn r hr _ _)
  -- The evaluated Latour cells have the augmentations of the chains of `Γ₀` and `Γ₁`. The points
  -- are those of `f₀` and `f₁` read through `Set.equivOfEq`, so the equations are chained as terms.
  refine ((congrArg _ (congrFun (morseBrownModel_comparison ..) x)).trans
    (CellChainSystem.cubicalChainModuleAugmentation_evaluatedChain ..)).trans ((hnorm x hx).trans
      (Finset.sum_congr rfl fun w _ ↦ congrArg (_ * ·) ?_))
  exact ((congrArg _ (congrFun (morseBrownModel_comparison ..) w)).trans
    (CellChainSystem.cubicalChainModuleAugmentation_evaluatedChain ..)).symm

end Transfer

end IsAdaptedPseudoGradient

end TauCeti
