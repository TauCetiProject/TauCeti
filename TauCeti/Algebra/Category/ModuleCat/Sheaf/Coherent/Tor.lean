/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Coherent.Restrict
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Derived.Tensor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Restrict
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Monoidal
public import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTor.Zero

/-!
# Tor sheaves of coherent modules are coherent

Let `(X, R)` be a ringed space whose sheaf of rings `R` is coherent, and let `F` and `G` be coherent
`R`-modules, that is, modules of finite presentation. Then the sheaves of modules
`Tor_n(F, G) = H⁻ⁿ(F ⊗ᴸ G)` are coherent for all `n`
(`SheafOfModules.isFinitePresentation_derivedTor`).

The proof is by induction on `n`, over all ringed spaces at once. For `n = 0` the sheaf is `F ⊗ G`.
In general the question is local, and `Tor` commutes with restriction to open subspaces, so there
may be assumed to be a short exact sequence `0 → K → Rᴵ → F → 0` with `I` finite. Here `K` is
coherent because `R` is, and `Tor_{n+1}(F, G)` is the kernel of `Tor_n(K, G) → Tor_n(Rᴵ, G)`, a
morphism of coherent modules by the induction hypothesis.

## References

* [Stacks Project, Section 17.12](https://stacks.math.columbia.edu/tag/01BU), coherent modules.
-/

public section

noncomputable section

universe u w

open CategoryTheory Limits TopologicalSpace

namespace TauCeti.SheafOfModules

open _root_.SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}

/-- The statement that `Tor_n` of coherent modules is coherent on all ringed spaces with coherent
sheaf of rings. -/
private def TorCoherent (n : ℕ) : Prop :=
  ∀ (X : TopCat.{u}) (R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) [R.IsCoherentRing]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (F G : SheafOfModules.{u} (ringCatSheaf R)) [F.IsFinitePresentation] [G.IsFinitePresentation],
    (((derivedTor _ n).obj F).obj G).IsFinitePresentation

private lemma torCoherent_zero : TorCoherent.{u, w} 0 := fun _ R _ _ F G _ _ ↦
  (isFinitePresentation (ringCatSheaf R)).prop_of_iso
    (((derivedTorZeroIso _).app F).app G).symm (isFinitePresentation_tensorObj (M := F) (N := G))

private lemma torCoherent_succ (n : ℕ) (h : TorCoherent.{u, u + 1} n) :
    TorCoherent.{u, w} (n + 1) := by
  intro X R _ _ F G _ _
  refine isFinitePresentation_of_restrictFunctor _ fun x ↦ ?_
  obtain ⟨U, hx, I, _, p, hp⟩ := exists_epi_free_restrictFunctor F x
  refine ⟨U, hx, ?_⟩
  -- restricting `R` and then forgetting commutativity is by definition the restriction of the
  -- underlying sheaf of rings, over which `restrictFunctor` has its values
  let R' := (U.isOpenEmbedding.sheafPullback CommRingCat).obj R
  let φ : ringCatSheaf R ⟶ ((Opens.map _).sheafPushforwardContinuous RingCat.{u} _ _).obj
    (ringCatSheaf R') := U.isOpenEmbedding.toPushforwardSheafPullback _
  let ρ : SheafOfModules.{u} (ringCatSheaf R) ⥤ SheafOfModules.{u} (ringCatSheaf R') :=
    restrictFunctor (ringCatSheaf R) U.isOpenEmbedding
  let ι : ρ ≅ SheafOfModules.pullback φ := restrictFunctorIsoPullback _ U.isOpenEmbedding
  have : PreservesFiniteLimits (SheafOfModules.pullback φ) :=
    preservesFiniteLimits_pullback_toPushforwardSheafPullback _ U.isOpenEmbedding
  let W := isFinitePresentation (ringCatSheaf R')
  let := HasDerivedCategory.standard (SheafOfModules.{u} (ringCatSheaf R'))
  have hW (M : SheafOfModules.{u} (ringCatSheaf R)) [M.IsFinitePresentation] :
      ((SheafOfModules.pullback φ).obj M).IsFinitePresentation :=
    W.prop_of_iso (ι.app M) (isFinitePresentation_restrictFunctor_obj _ _ M)
  have := hW F
  have := hW G
  let q : free I ⟶ (SheafOfModules.pullback φ).obj F := p ≫ ι.hom.app F
  have : Epi q := epi_comp' hp inferInstance
  have : (kernel q).IsFinitePresentation := W.prop_kernel q inferInstance inferInstance
  have hS : (ShortComplex.mk (kernel.ι q) q (kernel.condition q)).ShortExact :=
    { exact := ShortComplex.exact_kernel q }
  refine W.prop_of_iso (((pullbackDerivedTorIso φ (n + 1)).app F).app G ≪≫ (ι.app _).symm) ?_
  exact hS.prop_derivedTor_succ_left W _ n (h _ R' _ _) (h _ R' _ _)

/-- **Tor sheaves of coherent modules are coherent.** Over a coherent sheaf of rings, `Tor_n(F, G)`
is of finite presentation if `F` and `G` are. -/
instance _root_.SheafOfModules.isFinitePresentation_derivedTor [R.IsCoherentRing]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (F G : SheafOfModules.{u} (ringCatSheaf R)) [F.IsFinitePresentation] [G.IsFinitePresentation]
    (n : ℕ) : (((derivedTor _ n).obj F).obj G).IsFinitePresentation := by
  -- `torCoherent_succ` applies the induction hypothesis to the standard derived category of modules
  -- on an open subspace, whose morphisms lie in `Type (u + 1)`. So the induction runs in that
  -- universe, and one more step gives the result for the given derived category in universe `w`.
  have h (n : ℕ) : TorCoherent.{u, u + 1} n := by
    induction n with
    | zero => exact torCoherent_zero
    | succ n hn => exact torCoherent_succ n hn
  cases n with
  | zero => exact torCoherent_zero X R F G
  | succ n => exact torCoherent_succ n (h n) X R F G

end TauCeti.SheafOfModules
