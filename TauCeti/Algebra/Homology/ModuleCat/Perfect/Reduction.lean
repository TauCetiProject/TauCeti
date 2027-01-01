/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.Tower
public import TauCeti.Algebra.Homology.ModuleCat.Perfect.ResidueField
public import TauCeti.Algebra.Homology.ModuleCat.Tensor.BaseChange
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars

/-!
# Detecting perfection by reduction to the first stage of a tower

Suppose every maximal residue map of `R` factors through `R → S`. A pseudo-coherent
complex over `R` then has exactly the Tor intervals of its derived reduction to `S`.
In particular the reduction detects perfection.

For a surjective tower whose transition maps reflect units, stage zero has this property
over the limit ring. This applies to transitions with elementwise nilpotent kernels.
Thus once a bounded-above finite free model over the limit has been constructed, it
suffices to check perfection of its derived reduction at stage zero. No Noetherian
hypothesis is needed. Even over a Noetherian ring, bounded finitely generated cohomology
alone gives pseudo-coherence and need not give finite Tor amplitude.

## References

* [Stacks Project, Tag 0CQG](https://stacks.math.columbia.edu/tag/0CQG), proof of the
  effectivity of compatible perfect systems.
-/

public section

open CategoryTheory Limits DerivedCategory TauCeti TauCeti.DerivedDeRham

universe u w w'

namespace TauCeti.DerivedDeRham.IsPseudoCoherent

variable {R S : Type u} [CommRing R] [CommRing S]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} S)]
  {K : DerivedCategory (ModuleCat.{u} R)} (hK : IsPseudoCoherent R K) (f : R →+* S)
  (hf : ∀ (m : Ideal R) [m.IsMaximal], ∃ g : S →+* R ⧸ m, g.comp f = Ideal.Quotient.mk m)

include hK hf

/-- If every maximal residue map factors through `f`, derived extension along `f` detects
each Tor interval of a pseudo-coherent complex. -/
theorem torAmplitude_derivedExtendScalars_iff {a b : ℤ} :
    torAmplitude (ModuleCat.{u} S) a b ((derivedExtendScalars f).obj K) ↔
      torAmplitude (ModuleCat.{u} R) a b K := by
  refine ⟨fun h ↦ hK.torAmplitude_iff_residueField.2 fun m _ i hi ↦ ?_,
    f.torAmplitude_derivedExtendScalars⟩
  obtain ⟨g, hg⟩ := hf m
  let k := m.ResidueField
  let φ := (algebraMap (R ⧸ m) k).comp g
  have hφ : algebraMap R k = φ.comp f := by
    rw [RingHom.comp_assoc, hg]
    exact RingHom.ext fun x ↦ (m.algebraMap_quotient_residueField_mk x).symm
  let N := (ModuleCat.restrictScalars φ).obj (ModuleCat.of k k)
  let e : ModuleCat.of R k ≅ (ModuleCat.restrictScalars f).obj N :=
    (ModuleCat.restrictScalarsAlgebraMapIso (S := k) k).symm ≪≫
      (ModuleCat.restrictScalarsComp' f φ _ hφ).app _
  exact (f.torAmplitude_derivedExtendScalars_iff.1 h N i hi).of_iso
    ((homologyFunctor _ i).mapIso (((derivedTensor _).obj K).mapIso
      ((singleFunctor _ 0).mapIso e)))

/-- Perfection of a pseudo-coherent complex can be tested after any derived base change
through which every maximal residue map factors. -/
theorem isPerfect_derivedExtendScalars_iff :
    IsPerfect S ((derivedExtendScalars f).obj K) ↔ IsPerfect R K := by
  simp only [isPerfect_iff_isPseudoCoherent_and_finiteTorAmplitude, hK.baseChange f, hK,
    true_and, finiteTorAmplitude_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ hK.torAmplitude_derivedExtendScalars_iff f hf

end TauCeti.DerivedDeRham.IsPseudoCoherent

namespace CategoryTheory.Limits.IsLimit

variable {F : ℕᵒᵖ ⥤ CommRingCat.{u}} {c : Cone F}
  [HasDerivedCategory.{w} (ModuleCat.{u} c.pt)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (F.obj (Opposite.op 0)))]

/-- Over the limit of a surjective tower with unit-reflecting transitions, a pseudo-coherent
complex is perfect exactly when its derived reduction at stage zero is perfect. -/
theorem isPerfect_derivedExtendScalars_π_app_zero_iff (hc : IsLimit c)
    (hsurj : ∀ n, Function.Surjective (F.map (homOfLE (Nat.le_succ n)).op))
    (hlocal : ∀ n, IsLocalHom (F.map (homOfLE (Nat.le_succ n)).op).hom)
    {K : DerivedCategory (ModuleCat.{u} c.pt)} (hK : IsPseudoCoherent c.pt K) :
    IsPerfect (F.obj (Opposite.op 0))
      ((derivedExtendScalars (R := c.pt) (c.π.app (Opposite.op 0)).hom).obj K) ↔ IsPerfect c.pt K :=
  hK.isPerfect_derivedExtendScalars_iff _ fun m _ ↦
    (hc.existsUnique_comp_π_app_zero_eq_quotientMk_of_isLocalHom_map hsurj hlocal m).exists

end CategoryTheory.Limits.IsLimit
