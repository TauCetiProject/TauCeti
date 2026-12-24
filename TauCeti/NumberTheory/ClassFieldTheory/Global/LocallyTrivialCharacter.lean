/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.Topology.Instances.ZMod
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.NumberTheory.Chebotarev.Bauer.Basic
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.TrivialAction

/-!
# Locally trivial characters of the absolute Galois group of a number field

Let `K` be a number field. A continuous homomorphism from `G_K` to a discrete group that is
trivial on the decomposition groups at almost all finite places is trivial. In cohomological terms,
`Sha¹(K, A) = 0` for every discrete abelian group `A` with trivial action of `G_K`, for example for
`A = ℤ/n`.

The kernel of such a homomorphism `χ` is an open normal subgroup of `G_K`. Its fixed field `E` is a
finite Galois extension of `K`. If `χ` is trivial on the decomposition group at `v`, then `E`
embeds into `K_v`, so the
decomposition groups of `E/K` above `v` are trivial, so `v` splits completely in `E`. By Bauer's
criterion (`IntermediateField.le_iff_eventually_splitCompletely_imp_splitCompletely`), an extension
in which almost all places split completely is trivial.

The localization maps are those of Mathlib's `ContinuousCohomology.tateShafarevich`, along
`G_{K_v} → G_K`. The infinite places are not needed: with them the kernel can only become smaller.

## Main results

* `TauCeti.ClassFieldTheory.eq_one_of_forall_absoluteGaloisGroup_map_eq_one`: a continuous
  homomorphism from `G_K` to a discrete group that is trivial on almost all decomposition
  groups is trivial.
* `TauCeti.ClassFieldTheory.tateShafarevich_one_eq_bot_of_notMem`: a class in `H¹(G_K, A)`, for the
  trivial action on a discrete `A`, that vanishes at almost all finite places is zero.
* `TauCeti.ClassFieldTheory.tateShafarevich_one_eq_bot`: the case of all finite places.
* `TauCeti.ClassFieldTheory.tateShafarevich_one_zmod_eq_bot`: `Sha¹(K, ℤ/n) = 0`.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter VII, Proposition 4.6.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., §8.6 and (9.1.3).
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.ClassFieldTheory

open ContCohomology

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- **A homomorphism that is trivial on almost all decomposition groups is trivial.** Let `χ` be a
continuous homomorphism from the absolute Galois group of a number field `K` to a discrete
group, for example a character of finite order. If `χ` is trivial on the image of `G_{K_v}` for
every finite place `v` outside a finite set `S`, then `χ` is trivial. -/
theorem eq_one_of_forall_absoluteGaloisGroup_map_eq_one {A : Type*} [Group A]
    [TopologicalSpace A] [DiscreteTopology A] (χ : Field.absoluteGaloisGroup K →ₜ* A)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hχ : ∀ v ∉ S, ∀ g : Field.absoluteGaloisGroup (v.adicCompletion K),
      χ (Field.absoluteGaloisGroup.map (algebraMap K (v.adicCompletion K)) g) = 1) : χ = 1 := by
  -- The kernel of `χ` is an open normal subgroup. Its fixed field `E` is a finite Galois extension
  -- of `K`.
  let ψ : Gal(AlgebraicClosure K/K) →* A := χ.toMonoidHom
  have hψ : IsOpen (ψ.ker : Set Gal(AlgebraicClosure K/K)) :=
    (isOpen_discrete ({1} : Set A)).preimage χ.continuous_toFun
  have : ψ.ker.Normal := ψ.normal_ker
  let E : IntermediateField K (AlgebraicClosure K) := IntermediateField.fixedField ψ.ker
  have hE : E.fixingSubgroup = ψ.ker := IntermediateField.fixingSubgroup_fixedField_of_isOpen hψ
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_fixedField_of_isOpen hψ
  have : IsGalois K E := ⟨⟩
  have : NumberField E := NumberField.of_module_finite K E
  have : NumberField (⊥ : IntermediateField K (AlgebraicClosure K)) :=
    NumberField.of_module_finite K _
  -- Outside `S` every place splits completely in `E`, so `E ≤ K` by Bauer's criterion.
  have hbot : E ≤ ⊥ := by
    refine (IntermediateField.le_iff_eventually_splitCompletely_imp_splitCompletely E ⊥).2 ?_
    filter_upwards [S.eventually_cofinite_notMem] with v hv _
    obtain ⟨j⟩ := nonempty_algHom_of_forall_absoluteGaloisGroup_map (L := v.adicCompletion K) E
      fun g x hx ↦ (IntermediateField.mem_fixingSubgroup_iff E _).1
        (hE.ge (MonoidHom.mem_ker.2 (hχ v hv g))) x hx
    obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (R := 𝓞 K) (B := 𝓞 E) v
    have : w.asIdeal.LiesOver v.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.1 hw
    exact (NumberField.ncard_primesOver_eq_finrank_iff_stabilizer_eq_bot K E v.asIdeal w.asIdeal).2
      (HeightOneSpectrum.stabilizer_eq_bot_of_algHom_adicCompletion (w := w) j)
  have hker : ψ.ker = ⊤ := by
    rw [← hE, le_bot_iff.1 hbot, IntermediateField.fixingSubgroup_bot]
  exact ContinuousMonoidHom.ext fun g ↦ MonoidHom.mem_ker.1 (hker.ge (Subgroup.mem_top g))

section Cohomology

open _root_.ContinuousCohomology (tateShafarevich mem_tateShafarevich)

variable (A : TopRep.{u} ℤ (Field.absoluteGaloisGroup K)) [DiscreteTopology A.V]
  (htriv : ∀ (g : Field.absoluteGaloisGroup K) (a : A.V), A.ρ g a = a)

include htriv

/-- **A class of `H¹(G_K, A)` that vanishes at almost all finite places is zero**, for a number
field `K` and a discrete abelian group `A` with trivial action of `G_K`: the kernel of the
localization maps `H¹(G_K, A) → H¹(G_{K_v}, A)` at the finite places `v` outside a finite set `S` is
zero. -/
theorem tateShafarevich_one_eq_bot_of_notMem (S : Finset (HeightOneSpectrum (𝓞 K))) :
    tateShafarevich (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} ↦ v.val.adicCompletion K)
      A 1 = ⊥ :=
  (AddSubgroup.eq_bot_iff_forall _).2 fun x hx ↦
    eq_zero_of_forall_resMap_eq_zero A
      (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} ↦
        Field.absoluteGaloisGroup.map (algebraMap K (v.val.adicCompletion K)))
      (fun χ hχ ↦
        eq_one_of_forall_absoluteGaloisGroup_map_eq_one χ S fun v hv g ↦ hχ ⟨v, hv⟩ g)
      htriv x ((mem_tateShafarevich _ A 1 x).1 hx)

/-- **`Sha¹(K, A) = 0` for a trivial action**: for a number field `K` and a discrete abelian group
`A` with trivial action of `G_K`, a class in `H¹(G_K, A)` whose localizations at all finite places
vanish is zero. -/
theorem tateShafarevich_one_eq_bot :
    tateShafarevich (fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K) A 1 = ⊥ :=
  (AddSubgroup.eq_bot_iff_forall _).2 fun x hx ↦
    (AddSubgroup.eq_bot_iff_forall _).1 (tateShafarevich_one_eq_bot_of_notMem A htriv ∅) x <|
      (mem_tateShafarevich _ A 1 x).2 fun v ↦ (mem_tateShafarevich _ A 1 x).1 hx v.val

end Cohomology

/-- **`Sha¹(K, ℤ/n) = 0` for the trivial action** of the absolute Galois group of a number field
`K`: a class in `H¹(G_K, ℤ/n)` whose localizations at all finite places vanish is zero. -/
theorem tateShafarevich_one_zmod_eq_bot (K : Type) [Field K] [NumberField K] (n : ℕ) :
    _root_.ContinuousCohomology.tateShafarevich
      (fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K)
      (TopRep.of (ContRepresentation.trivial ℤ (Field.absoluteGaloisGroup K) (ZMod n))) 1 = ⊥ :=
  have : DiscreteTopology
      (TopRep.of (ContRepresentation.trivial ℤ (Field.absoluteGaloisGroup K) (ZMod n))).V :=
    inferInstanceAs (DiscreteTopology (ZMod n))
  tateShafarevich_one_eq_bot _ fun g a ↦ ContRepresentation.trivial_apply g a

end TauCeti.ClassFieldTheory
