/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.ClassFieldTheory.Global.FrobeniusGeneration
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# Locally trivial characters of the absolute Galois group of a number field

Let `K` be a number field. A continuous homomorphism from `G_K` to a discrete solvable group that is
trivial on the decomposition groups at almost all finite places is trivial. In cohomological terms,
`Sha¹(K, A) = 0` for every discrete abelian group `A` with trivial action of `G_K`, for example for
`A = ℤ/n`.

The kernel of such a homomorphism `χ` is the group of a finite Galois extension `E/K` with solvable
Galois group. If `χ` is trivial on the decomposition group at `v`, then `E` embeds into `K_v`, so
the decomposition groups of `E/K` above `v` are trivial. By
`TauCeti.ClassFieldTheory.finrank_eq_one_of_stabilizer_eq_bot`, a solvable extension with this
property at almost all `v` is trivial. The Chebotarev density theorem is not used.

The localization maps are those of Mathlib's `ContinuousCohomology.tateShafarevich`, along
`G_{K_v} → G_K`. The infinite places are not needed: with them the kernel can only become smaller.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.stabilizer_eq_bot_of_algHom_adicCompletion`: if the normal
  extension `L/K` embeds into `K_v`, then its decomposition groups above `v` are trivial.
* `TauCeti.ClassFieldTheory.eq_one_of_forall_absoluteGaloisGroup_map_eq_one`: a continuous
  homomorphism from `G_K` to a discrete solvable group that is trivial on almost all decomposition
  groups is trivial.
* `TauCeti.ContCohomology.eq_zero_of_forall_resMap_eq_zero`: for a trivial action, restriction to a
  family of groups detects classes in `H¹(G, A)` if it detects homomorphisms `G → A`.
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
open scoped Pointwise AdicCompletionExtension

/-- **An extension that embeds into `K_v` splits completely at `v`.** Let `L/K` be a normal
extension of number fields with a `K`-embedding `L → K_v` into the completion at a finite place `v`
of `K`. Then the decomposition group of every place `w` of `L` above `v` is trivial. -/
theorem IsDedekindDomain.HeightOneSpectrum.stabilizer_eq_bot_of_algHom_adicCompletion
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [Normal K L]
    {v : HeightOneSpectrum (𝓞 K)} (j : L →ₐ[K] v.adicCompletion K)
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal = ⊥ := by
  -- The embeddings of `L` into `L_w` through `K_v` and through `L` differ by an automorphism.
  obtain ⟨h, hh⟩ :=
    ((IsScalarTower.toAlgHom K (v.adicCompletion K) (w.adicCompletion L)).comp
      j).exists_comp_eq_of_normal (IsScalarTower.toAlgHom K L (w.adicCompletion L))
  exact stabilizer_eq_bot_of_adjoin_eq_top (v := v) (IntermediateField.adjoin_univ K L)
    fun x _ ↦ ⟨j (h x), DFunLike.congr_fun hh x⟩

namespace TauCeti.ClassFieldTheory

open CategoryTheory ContCohomology

/-- Let `E` be an intermediate field of `Kᵃˡᵍ/K` that is fixed by the image of `G_L` in `G_K`, for
an extension `L/K` with `L` perfect. Then `E` embeds into `L` over `K`. -/
private theorem nonempty_algHom_of_forall_absoluteGaloisGroup_map {K L : Type*} [Field K] [Field L]
    [CharZero L] [Algebra K L] (E : IntermediateField K (AlgebraicClosure K))
    (hE : ∀ (g : Field.absoluteGaloisGroup L), ∀ x ∈ E,
      DFunLike.coe (F := Gal(AlgebraicClosure K/K))
        (Field.absoluteGaloisGroup.map (algebraMap K L) g) x = x) :
    Nonempty (E →ₐ[K] L) := by
  -- Mathlib's map is restriction along an embedding `ι` of algebraic closures.
  obtain ⟨ι, hιK, hι⟩ : ∃ ι : AlgebraicClosure K →+* AlgebraicClosure L,
      (∀ c : K, ι (algebraMap K (AlgebraicClosure K) c) =
        algebraMap L (AlgebraicClosure L) (algebraMap K L c)) ∧
      ∀ (g : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
        ι (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
          (Field.absoluteGaloisGroup.map (algebraMap K L) g) x) =
          DFunLike.coe (F := Gal(AlgebraicClosure L/L)) g (ι x) := by
    generalize algebraMap K L = f
    let : Algebra K L := f.toAlgebra
    let ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
    let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := ι.toAlgebra
    exact ⟨ι, fun c ↦ (ι.commutes c).trans (IsScalarTower.algebraMap_apply K L _ c),
      absoluteGaloisGroup_mapOfAlgebra_commutes K L⟩
  let ιE : E →ₐ[K] AlgebraicClosure L :=
    { ι.comp (algebraMap E (AlgebraicClosure K)) with
      commutes' := fun c ↦ (hιK c).trans (IsScalarTower.algebraMap_apply K L _ c).symm }
  let R : L →ₐ[K] AlgebraicClosure L := IsScalarTower.toAlgHom K L (AlgebraicClosure L)
  -- The image of `E` is fixed by `G_L`, so it lies in `L`.
  have hR (x : E) : ιE x ∈ R.range := by
    have hfix : ∀ g : Gal(AlgebraicClosure L/L), g (ιE x) = ιE x := fun g ↦
      (hι g x).symm.trans (congrArg ι (hE g x x.property))
    exact (InfiniteGalois.mem_range_algebraMap_iff_fixed (ιE x)).2 hfix
  exact ⟨((AlgEquiv.ofInjective R R.injective).symm : R.range →ₐ[K] L).comp
    (ιE.codRestrict R.range hR)⟩

variable {K : Type} [Field K] [NumberField K]

/-- **A homomorphism that is trivial on almost all decomposition groups is trivial.** Let `χ` be a
continuous homomorphism from the absolute Galois group of a number field `K` to a discrete solvable
group, for example a character of finite order. If `χ` is trivial on the image of `G_{K_v}` for
every finite place `v` outside a finite set `S`, then `χ` is trivial. -/
theorem eq_one_of_forall_absoluteGaloisGroup_map_eq_one {A : Type*} [Group A] [Group.IsSolvable A]
    [TopologicalSpace A] [DiscreteTopology A] (χ : Field.absoluteGaloisGroup K →ₜ* A)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hχ : ∀ v ∉ S, ∀ g : Field.absoluteGaloisGroup (v.adicCompletion K),
      χ (Field.absoluteGaloisGroup.map (algebraMap K (v.adicCompletion K)) g) = 1) : χ = 1 := by
  -- The kernel of `χ` is the group of a finite Galois extension `E/K` with solvable Galois group.
  let ψ : Gal(AlgebraicClosure K/K) →* A := χ.toMonoidHom
  have hψ : IsOpen (ψ.ker : Set Gal(AlgebraicClosure K/K)) :=
    (isOpen_discrete ({1} : Set A)).preimage χ.continuous_toFun
  let H : ClosedSubgroup Gal(AlgebraicClosure K/K) := ⟨ψ.ker, ψ.ker.isClosed_of_isOpen hψ⟩
  have : H.toSubgroup.Normal := ψ.normal_ker
  let E : IntermediateField K (AlgebraicClosure K) := IntermediateField.fixedField H.toSubgroup
  have hE : E.fixingSubgroup = ψ.ker := InfiniteGalois.fixingSubgroup_fixedField H
  have : FiniteDimensional K E :=
    (InfiniteGalois.isOpen_iff_finite E).1 (by rw [hE]; exact hψ)
  have : IsGalois K E := (InfiniteGalois.normal_iff_isGalois E).1 (by rw [hE]; exact ψ.normal_ker)
  have : NumberField E := NumberField.of_module_finite K E
  have : Group.IsSolvable (E ≃ₐ[K] E) :=
    Group.isSolvable_of_isSolvable_injective
      (f := (QuotientGroup.kerLift ψ).comp
        (InfiniteGalois.normalAutEquivQuotient H).symm.toMonoidHom)
      ((QuotientGroup.kerLift_injective ψ).comp
        (InfiniteGalois.normalAutEquivQuotient H).symm.injective)
  -- Outside `S` the decomposition groups of `E/K` are trivial, so `E = K`.
  have hrank : Module.finrank K E = 1 := finrank_eq_one_of_stabilizer_eq_bot S fun v hv ↦ by
    obtain ⟨j⟩ := nonempty_algHom_of_forall_absoluteGaloisGroup_map (L := v.adicCompletion K) E
      fun g x hx ↦ (IntermediateField.mem_fixingSubgroup_iff E _).1
        (hE.ge (MonoidHom.mem_ker.2 (hχ v hv g))) x hx
    obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (R := 𝓞 K) (B := 𝓞 E) v
    have hL : w.asIdeal.LiesOver v.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.1 hw
    exact ⟨⟨w, hL⟩, HeightOneSpectrum.stabilizer_eq_bot_of_algHom_adicCompletion j w⟩
  have hker : ψ.ker = ⊤ := by
    rw [← hE, IntermediateField.finrank_eq_one_iff.1 hrank, IntermediateField.fixingSubgroup_bot]
  exact ContinuousMonoidHom.ext fun g ↦ MonoidHom.mem_ker.1 (hker.ge (Subgroup.mem_top g))

section Cohomology

open _root_.ContinuousCohomology (resMap tateShafarevich mem_tateShafarevich)

section Abstract

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : TopRep.{0} ℤ G) [DiscreteTopology A.V]

attribute [local instance] TopRep.distribMulAction

/-- For a trivial action, let `z` be a cocycle whose class restricts to zero along `φ : H → G`.
Then `z` vanishes on the image of `φ`. -/
private theorem apply_eq_zero_of_resMap_eq_zero {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : H →ₜ* G) [ContinuousSMul G A.V]
    (hsmul : ∀ (g : G) (a : A.V), g • a = a) (z : Z1 G A.V)
    (hz : (resMap φ (𝟙 (TopRep.res (φ : H →* G) A)) 1).hom
      (A.explicitH1AddEquivContinuousCohomologyOfDiscrete z) = 0) (h : H) :
    (z : G → A.V) (φ h) = 0 := by
  -- `Y` is `A` as a representation of `H`.
  let Y : TopRep ℤ H := TopRep.res (φ : H →* G) A
  have : DiscreteTopology Y.V := inferInstanceAs (DiscreteTopology A.V)
  have hsmulY (h : H) (a : Y.V) : h • a = a := hsmul (φ h) a
  have : ContinuousSMul H Y.V := ⟨by simpa only [hsmulY] using continuous_snd⟩
  let i : A.V →+ Y.V := AddMonoidHom.id A.V
  have hloc := Y.explicitH1AddEquivContinuousCohomologyOfDiscrete.injective <|
    (A.explicitH1AddEquivContinuousCohomologyOfDiscrete_map Y φ (𝟙 _) i
      (fun _ ↦ rfl) z).symm.trans <| hz.trans (map_zero _).symm
  rw [explicitMap1_mk] at hloc
  have hhom := (H1EquivOfSmulEqSelf_mk hsmulY _).symm.trans
    ((congrArg (H1EquivOfSmulEqSelf hsmulY) hloc).trans (map_zero _))
  exact (cocyclesMap1_apply _ _ _ _ φ i _ _ z h).symm.trans <| Multiplicative.ofAdd.injective <|
    (Z1EquivOfSmulEqSelf_apply hsmulY _ h).symm.trans <|
      DFunLike.congr_fun (congrArg Additive.toMul hhom) h

/-- For a trivial action, the character of a class that restricts to zero along `φ : H → G` is
trivial on the image of `φ`. -/
private theorem H1EquivOfSmulEqSelf_apply_eq_one {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : H →ₜ* G) [ContinuousSMul G A.V]
    (hsmul : ∀ (g : G) (a : A.V), g • a = a) (c : H1 G A.V)
    (hc : (resMap φ (𝟙 (TopRep.res (φ : H →* G) A)) 1).hom
      (A.explicitH1AddEquivContinuousCohomologyOfDiscrete c) = 0) (h : H) :
    Additive.toMul (H1EquivOfSmulEqSelf hsmul c) (φ h) = 1 := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  exact (DFunLike.congr_fun (congrArg Additive.toMul (H1EquivOfSmulEqSelf_mk hsmul z)) _).trans <|
    (Z1EquivOfSmulEqSelf_apply hsmul z _).trans <| congrArg Multiplicative.ofAdd <|
      apply_eq_zero_of_resMap_eq_zero A φ hsmul z hc h

variable {V : Type*} {H : V → Type} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  (hφ : ∀ χ : G →ₜ* Multiplicative A.V, (∀ v, ∀ h : H v, χ (φ v h) = 1) → χ = 1)

include hφ in
/-- The explicit form of `TauCeti.ContCohomology.eq_zero_of_forall_resMap_eq_zero`. -/
private theorem explicit_eq_zero_of_forall_resMap_eq_zero [ContinuousSMul G A.V]
    (hsmul : ∀ (g : G) (a : A.V), g • a = a) (c : H1 G A.V)
    (hc : ∀ v, (resMap (φ v) (𝟙 (TopRep.res (φ v : H v →* G) A)) 1).hom
      (A.explicitH1AddEquivContinuousCohomologyOfDiscrete c) = 0) : c = 0 := by
  have hone : Additive.toMul (H1EquivOfSmulEqSelf hsmul c) = 1 := hφ _ fun v h ↦
    H1EquivOfSmulEqSelf_apply_eq_one A (φ v) hsmul c (hc v) h
  refine (H1EquivOfSmulEqSelf hsmul).injective ?_
  rw [map_zero]
  exact Additive.toMul.injective hone

include hφ in
/-- **Restriction to a family of groups detects `H¹` with trivial action** if it detects
homomorphisms. Let `G` act trivially on a discrete abelian group `A`, and let `φ v : H v → G` be
continuous homomorphisms such that every continuous homomorphism `G → A` that is trivial on the
image of each `φ v` is trivial. Then a class in `H¹(G, A)` that restricts to zero along each `φ v`
is zero. -/
theorem _root_.TauCeti.ContCohomology.eq_zero_of_forall_resMap_eq_zero
    (htriv : ∀ (g : G) (a : A.V), A.ρ g a = a) (x : _root_.continuousCohomology 1 A)
    (hx : ∀ v, (resMap (φ v) (𝟙 (TopRep.res (φ v : H v →* G) A)) 1).hom x = 0) : x = 0 := by
  have hsmul (g : G) (a : A.V) : g • a = a := (TopRep.distribMulAction_smul A g a).trans (htriv g a)
  have : ContinuousSMul G A.V := ⟨by simpa only [hsmul] using continuous_snd⟩
  obtain ⟨c, rfl⟩ := A.explicitH1AddEquivContinuousCohomologyOfDiscrete.surjective x
  rw [explicit_eq_zero_of_forall_resMap_eq_zero A φ hφ hsmul c hx, map_zero]

end Abstract

variable (A : TopRep.{0} ℤ (Field.absoluteGaloisGroup K)) [DiscreteTopology A.V]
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

variable (K) in
/-- **`Sha¹(K, ℤ/n) = 0` for the trivial action** of the absolute Galois group of a number field
`K`: a class in `H¹(G_K, ℤ/n)` whose localizations at all finite places vanish is zero. -/
theorem tateShafarevich_one_zmod_eq_bot (n : ℕ) :
    _root_.ContinuousCohomology.tateShafarevich
      (fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K)
      (TopRep.of (ContRepresentation.trivial ℤ (Field.absoluteGaloisGroup K) (ZMod n))) 1 = ⊥ :=
  have : DiscreteTopology
      (TopRep.of (ContRepresentation.trivial ℤ (Field.absoluteGaloisGroup K) (ZMod n))).V :=
    inferInstanceAs (DiscreteTopology (ZMod n))
  tateShafarevich_one_eq_bot _ fun g a ↦ ContRepresentation.trivial_apply g a

end TauCeti.ClassFieldTheory
