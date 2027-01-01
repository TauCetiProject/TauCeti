/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.TwoWeylCocharacter
public import TauCeti.Algebra.GroupAction.TypeTags
import TauCeti.Algebra.AlgebraicGroup.Dynamic.TwoWeylCocharacter
import TauCeti.LinearAlgebra.RootSystem.Dominance
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.WeightAction

/-!
# The Weyl group of a torus is the Weyl group of its root datum

Let `G = Spec H` be an affine group of finite type over a field `k` and let `T = D(M) → G` be a
closed split torus with character lattice `M`. Its Weyl group `BialgHom.weylGroup π hπ` consists of
the automorphisms of the characters of `T` induced by points of `G(k)` normalizing `T`. Let `P` be a
root datum on `M` with a base `b`, whose roots are the nontrivial adjoint weights of `T` and whose
reflections belong to this group. This file shows that, for `G` smooth and connected, the Weyl group
of `T` is the Weyl group of `P` (`BialgHom.weylGroup_eq_map_weylGroup`).

Neither reductivity of `G` nor maximality of `T` is assumed, and `k` need not be algebraically
closed; the hypothesis on the reflections says that they are realized by points over `k`. The root
datum is an input: that a reductive group has one is not proved here.

## Outline of the proof

An element `w` of the Weyl group of `T` permutes the roots and normalizes a finite group containing
the reflections, so it is an automorphism of `P` (`BialgHom.weylGroup_le_range_toMulAut`). After
multiplying it by an element of the Weyl group of `P`, it preserves the base, and hence fixes the
cocharacter `2ρ^∨`. A point inducing it therefore centralizes `2ρ^∨`. The centralizer of `2ρ^∨` is
that of `T`
(`BialgHom.leviDefiningHopfIdeal_cocharacter_twoWeylCocharacter_eq_centralizerHopfIdeal`), so `w` is
trivial.

## Main definitions

* `BialgHom.weylGroupEquiv`: the resulting isomorphism of the Weyl group of `T` with that of `P`,
  over any base ring with connected spectrum over which the two groups agree.

## Main results

* `BialgHom.exists_mem_posRoots_eq_ofAdd_root`: the nontrivial adjoint weights on which a
  cocharacter is nonnegative are positive roots, if it is positive on the simple roots.
* `BialgHom.adjointWeightSpace_ofAdd_map_root_pow_eq_bot`: proper multiples of a root are not
  adjoint weights, if the root datum is reduced and the nontrivial adjoint weights are roots.
* `BialgHom.weylGroup_le_range_toMulAut`: the Weyl group of `T` acts by automorphisms of `P`.
* `BialgHom.eq_one_of_mem_weylGroup_of_twoWeylCocharacter_comp_eq`: an element of the Weyl group of
  `T` fixing `2ρ^∨` is trivial.
* `BialgHom.map_weylGroup_le_weylGroup`: the Weyl group of `T` contains the Weyl group of `P`.
* `BialgHom.weylGroup_eq_map_weylGroup`: the Weyl group of `T` is the Weyl group of `P`.
* `BialgHom.exists_mem_weylGroup_comp_eq_iff`: additive maps on the characters are conjugate under
  the Weyl group of `T` exactly when they are conjugate under that of `P`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21, for the Weyl group of a split reductive group.
-/

public section

open RootPairing TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u v w x y

section General

variable {R : Type u} {H : Type v} {M : Type w} {ι : Type x} {N : Type y} [CommRing R] [CommRing H]
  [HopfAlgebra R H] [AddCommGroup M] [AddCommGroup N]
  {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)} {P : RootDatum ι M N}

/-- A root datum whose roots are nontrivial adjoint weights has finitely many roots. -/
theorem finite_index_of_range_root_subset_nontrivialAdjointWeights
    [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)]
    (hroots : (Set.range fun i ↦ Multiplicative.ofAdd (P.root i)) ⊆
      Derivation.nontrivialAdjointWeights π) : Finite ι :=
  Set.finite_range_iff (Multiplicative.ofAdd.injective.comp P.root.injective) |>.mp
    ((Derivation.finite_nontrivialAdjointWeights π).subset hroots)

/-- Let the nontrivial adjoint weights of `D(M)` be roots of a root datum with base `b`, and let the
cocharacter `ψ` be positive on the simple roots. Then the nontrivial adjoint weights on which `ψ` is
nonnegative are positive roots. -/
theorem exists_mem_posRoots_eq_ofAdd_root [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)] {b : P.Base}
    {ψ : Multiplicative M →* Multiplicative ℤ}
    (hroot : ∀ α ∈ Derivation.nontrivialAdjointWeights π, ∃ i, α = .ofAdd (P.root i))
    (hψ : ∀ i ∈ b.support, 0 < DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ)
    {α : Multiplicative M} (hα : α ∈ Derivation.nontrivialAdjointWeights π)
    (h : 0 ≤ DiagonalizableGroup.pairing α ψ) :
    ∃ i ∈ posRoots P b, α = .ofAdd (P.root i) := by
  obtain ⟨i, rfl⟩ := hroot α hα
  exact ⟨i, P.mem_posRoots_of_map_root_nonneg b (f := AddMonoidHom.toMultiplicative.symm ψ)
    (by simpa [DiagonalizableGroup.pairing_def] using hψ)
    (by simpa [DiagonalizableGroup.pairing_def] using h), rfl⟩

/-- **Proper multiples of a root are not weights.** Let `P` be a reduced root datum whose weight
lattice is embedded into the characters of `D(M)` by `f`, such that the nontrivial adjoint weights
are among the images of the roots. Then the image of `n α_i` with `n ≥ 2` is not an adjoint
weight. -/
theorem adjointWeightSpace_ofAdd_map_root_pow_eq_bot
    [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)] {X : Type*} [AddCommGroup X]
    {P : RootDatum ι X N} [P.IsReduced] {f : X →+ M} (hf : Function.Injective f)
    (hroot : Derivation.nontrivialAdjointWeights π ⊆
      Set.range fun i ↦ Multiplicative.ofAdd (f (P.root i))) (i : ι) {n : ℕ} (hn : 2 ≤ n) :
    Derivation.adjointWeightSpace π (.ofAdd (f (P.root i)) ^ n) = ⊥ := by
  have : n.AtLeastTwo := ⟨hn⟩
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  have : HasUniqueDiv X := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  rw [← ofAdd_nsmul, ← map_nsmul]
  refine Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights (fun h ↦ ?_)
    fun h ↦ ?_
  · rw [ofAdd_eq_one, map_eq_zero_iff f hf, smul_eq_zero_iff_right (by lia)] at h
    exact P.ne_zero i h
  · obtain ⟨j, hj⟩ := hroot h
    exact P.nsmul_notMem_range_root (n := n) (i := i) ⟨j, hf (Multiplicative.ofAdd.injective hj)⟩

/-- If the reflections of `P` are induced by points of `G` normalizing `T`, then so are all elements
of the Weyl group of `P`. -/
theorem map_weylGroup_le_weylGroup [ConnectedSpace (PrimeSpectrum R)]
    {hπ : Function.Surjective π}
    (hrefl : ∀ i, MulDistribMulAction.toMulAut P.Aut (Multiplicative M)
      (Equiv.reflection P i) ∈ weylGroup π hπ) :
    P.weylGroup.map (MulDistribMulAction.toMulAut P.Aut (Multiplicative M)) ≤ weylGroup π hπ := by
  rw [RootPairing.weylGroup, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact hrefl i

/-- **The identification of the Weyl group of `T` with the Weyl group of `P`**, when the two are the
same group of automorphisms of the characters. It is characterized by the actions on the characters
(`BialgHom.weylGroupEquiv_smul`). -/
noncomputable def weylGroupEquiv [ConnectedSpace (PrimeSpectrum R)] {hπ : Function.Surjective π}
    (h : weylGroup π hπ =
      P.weylGroup.map (MulDistribMulAction.toMulAut P.Aut (Multiplicative M))) :
    weylGroup π hπ ≃* P.weylGroup :=
  have hinj : Function.Injective (MulDistribMulAction.toMulAut P.Aut (Multiplicative M)) :=
    fun a b hab ↦ FaithfulSMul.eq_of_smul_eq_smul fun x : M ↦ Multiplicative.ofAdd.injective <| by
      simpa only [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply,
        ← Multiplicative.ofAdd_smul] using DFunLike.congr_fun hab (.ofAdd x)
  (MulEquiv.subgroupCongr h).trans (P.weylGroup.equivMapOfInjective _ hinj).symm

/-- The element of the Weyl group of the torus which corresponds to an element of the Weyl group of
the root datum acts on the characters in the same way. -/
@[simp]
theorem coe_weylGroupEquiv_symm_apply [ConnectedSpace (PrimeSpectrum R)]
    {hπ : Function.Surjective π}
    (h : weylGroup π hπ =
      P.weylGroup.map (MulDistribMulAction.toMulAut P.Aut (Multiplicative M)))
    (v : P.weylGroup) (x : M) :
    ((weylGroupEquiv h).symm v).val (.ofAdd x) = .ofAdd (v • x) := by
  have hv : ((weylGroupEquiv h).symm v).val =
      MulDistribMulAction.toMulAut P.Aut (Multiplicative M) v := by
    rw [weylGroupEquiv, MulEquiv.symm_trans_apply, MulEquiv.symm_symm,
      MulEquiv.subgroupCongr_symm_apply]
    exact Subgroup.coe_equivMapOfInjective_apply ..
  rw [hv, MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply,
    ← Multiplicative.ofAdd_smul, Subgroup.smul_def]

/-- The element of the Weyl group of the root datum which corresponds to an element of the Weyl
group of the torus acts on the characters in the same way. -/
@[simp]
theorem weylGroupEquiv_smul [ConnectedSpace (PrimeSpectrum R)] {hπ : Function.Surjective π}
    (h : weylGroup π hπ =
      P.weylGroup.map (MulDistribMulAction.toMulAut P.Aut (Multiplicative M)))
    (w : weylGroup π hπ) (x : M) :
    weylGroupEquiv h w • x = (w.val (.ofAdd x)).toAdd := by
  rw [← toAdd_ofAdd (weylGroupEquiv h w • x), ← coe_weylGroupEquiv_symm_apply h,
    MulEquiv.symm_apply_apply]

end General

variable {k H M : Type u} {ι : Type v} {N : Type w} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup M] [AddCommGroup N] {π : H →ₐc[k] MonoidAlgebra k (Multiplicative M)}
  {hπ : Function.Surjective π} {P : RootDatum ι M N}

/-- **The Weyl group of `T` acts on the characters by automorphisms of the root datum**, when the
roots are the nontrivial adjoint weights and the reflections are induced by points normalizing
`T`. Neither connectedness nor smoothness of `G` is needed. -/
theorem weylGroup_le_range_toMulAut [Algebra.FiniteType k H]
    (hroots : Derivation.nontrivialAdjointWeights π =
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i))
    (hrefl : ∀ i, MulDistribMulAction.toMulAut P.Aut (Multiplicative M)
      (Equiv.reflection P i) ∈ weylGroup π hπ) :
    weylGroup π hπ ≤ (MulDistribMulAction.toMulAut P.Aut (Multiplicative M)).range := by
  have := finite_index_of_range_root_subset_nontrivialAdjointWeights hroots.ge
  intro w hw
  -- Linear automorphisms of `M` as automorphisms of the character group `Multiplicative M`. By
  -- definition, a group acting on `M` acts on `Multiplicative M` through the action on `M`.
  let φ := MulDistribMulAction.toMulAut (M ≃ₗ[ℤ] M) (Multiplicative M)
  have hφ : Function.Injective φ := fun a a' h ↦ LinearEquiv.ext fun m ↦
    Multiplicative.ofAdd.injective (DFunLike.congr_fun h (Multiplicative.ofAdd m))
  have hφP (f : P.Aut) : φ (Equiv.weightHom P f) = MulDistribMulAction.toMulAut P.Aut _ f :=
    MulEquiv.ext fun χ ↦ congrArg Multiplicative.ofAdd (Equiv.weightHom_apply_eq_smul P f χ.toAdd)
  obtain ⟨a, rfl⟩ : ∃ a, φ a = w :=
    ⟨(AddEquiv.toMultiplicative.symm w).toIntLinearEquiv, MulEquiv.ext fun _ ↦ rfl⟩
  -- `w` permutes the roots and normalizes the Weyl group of `T`, which contains the reflections.
  obtain ⟨f, rfl⟩ : a ∈ (Equiv.weightHom P).range := by
    refine mem_range_weightHom_of_conj_mem hφ (weylGroup π hπ) (fun i ↦ ?_) (fun a' ha' ↦ ?_)
      fun i ↦ ?_
    · rw [← Equiv.reflection_weightEquiv, ← Equiv.weightHom_apply, hφP]
      exact hrefl i
    · rw [map_mul, map_mul, map_inv]
      exact mul_mem (mul_mem hw ha') (inv_mem hw)
    · have hi := (mem_nontrivialAdjointWeights_apply_iff_of_mem_weylGroup π hπ hw
        (Multiplicative.ofAdd (P.root i))).mpr (hroots ▸ Set.mem_range_self i)
      rw [hroots] at hi
      obtain ⟨j, hj⟩ := hi
      exact ⟨j, Multiplicative.ofAdd.injective hj⟩
  exact ⟨f, (hφP f).symm⟩

variable [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **An element of the Weyl group of `T` fixing `2ρ^∨` is trivial**, when every nontrivial adjoint
weight is a root: a normalizing point inducing it centralizes `2ρ^∨`, hence `T`. -/
theorem eq_one_of_mem_weylGroup_of_twoWeylCocharacter_comp_eq [Finite ι] (b : P.Base)
    (hroots : Derivation.nontrivialAdjointWeights π ⊆
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i))
    {w : MulAut (Multiplicative M)} (hw : w ∈ weylGroup π hπ)
    (h : (P.twoWeylCocharacter b).comp w.toMonoidHom = P.twoWeylCocharacter b) : w = 1 := by
  obtain ⟨g, rfl⟩ := (mem_weylGroup_iff_exists_normalizerCharacterHom_eq π hπ).mp hw
  -- The inverse of `g` centralizes `2ρ^∨`, so it centralizes `T`.
  have hg : (π.cocharacter (P.twoWeylCocharacter b)).conjCocharacter (g⁻¹ : normalizerPoints π hπ) =
      π.cocharacter (P.twoWeylCocharacter b) := by
    rw [conjCocharacter_cocharacter, inv_inv, h]
  rw [conjCocharacter_eq_self_iff, mem_levi_iff_toIdeal_le_ker,
    leviDefiningHopfIdeal_cocharacter_twoWeylCocharacter_eq_centralizerHopfIdeal b hroots] at hg
  rw [← inv_eq_one, ← map_inv]
  exact (normalizerCharacterHom_eq_one_iff_centralizerHopfIdeal_le_ker π hπ g⁻¹).mpr hg

/-- **The Weyl group of a torus is the Weyl group of its root datum.** Let `G` be a smooth
connected group over a field. If the roots of `P` are the nontrivial adjoint weights of `T` and the
reflections of `P` are induced by points of `G` normalizing `T`, then all automorphisms of the
characters induced by such points come from the Weyl group of `P`. -/
theorem weylGroup_eq_map_weylGroup (b : P.Base)
    (hroots : Derivation.nontrivialAdjointWeights π =
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i))
    (hrefl : ∀ i, MulDistribMulAction.toMulAut P.Aut (Multiplicative M)
      (Equiv.reflection P i) ∈ weylGroup π hπ) :
    weylGroup π hπ =
      P.weylGroup.map (MulDistribMulAction.toMulAut P.Aut (Multiplicative M)) := by
  have := finite_index_of_range_root_subset_nontrivialAdjointWeights hroots.ge
  have := b.isReduced
  have hle := map_weylGroup_le_weylGroup hrefl
  refine le_antisymm (fun w hw ↦ ?_) hle
  obtain ⟨f, rfl⟩ := weylGroup_le_range_toMulAut hroots hrefl hw
  -- Up to the Weyl group of `P`, `f` preserves the base, hence fixes `2ρ^∨`, so it is trivial.
  obtain ⟨v, hv, hvf⟩ := b.exists_weylGroup_mul_eq_basedPart f
  have h1 : MulDistribMulAction.toMulAut P.Aut (Multiplicative M) (v * f) = 1 := by
    refine eq_one_of_mem_weylGroup_of_twoWeylCocharacter_comp_eq b hroots.le (hπ := hπ) ?_ ?_
    · rw [map_mul]
      exact mul_mem (hle (Subgroup.mem_map_of_mem _ hv)) hw
    · refine MonoidHom.ext fun χ ↦ Multiplicative.toAdd.injective ?_
      have h := P.pairing_ofAdd_smul_twoWeylCocharacter_of_mem_basedAut b
        (hvf ▸ (b.basedPart f).property) χ.toAdd
      simpa only [DiagonalizableGroup.pairing_def, Multiplicative.ofAdd_smul, ofAdd_toAdd,
        MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulDistribMulAction.toMulAut_apply,
        MulDistribMulAction.toMulEquiv_apply] using h
  exact ⟨v⁻¹, P.weylGroup.inv_mem hv, by rw [map_inv, inv_eq_iff_mul_eq_one, ← map_mul, h1]⟩

/-- **Conjugacy of additive maps on the characters** under the Weyl group of a torus is conjugacy
under the Weyl group of its root datum. This applies to integral and to real cocharacters. -/
theorem exists_mem_weylGroup_comp_eq_iff (b : P.Base)
    (hroots : Derivation.nontrivialAdjointWeights π =
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i))
    (hrefl : ∀ i, MulDistribMulAction.toMulAut P.Aut (Multiplicative M)
      (Equiv.reflection P i) ∈ weylGroup π hπ)
    {A : Type*} [AddCommGroup A] {ν ν' : Additive (Multiplicative M) →+ A} :
    (∃ w ∈ weylGroup π hπ, ν'.comp (MonoidHom.toAdditive w.toMonoidHom) = ν) ↔
      ∃ w : P.weylGroup, ∀ m, ν' (.ofMul (.ofAdd (w • m))) = ν (.ofMul (.ofAdd m)) := by
  rw [weylGroup_eq_map_weylGroup b hroots hrefl]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨⟨w, hw⟩, fun m ↦ by simp⟩
  · rintro ⟨w, h⟩
    refine ⟨_, Subgroup.mem_map_of_mem _ w.property, AddMonoidHom.ext fun χ ↦ ?_⟩
    simpa [Subgroup.smul_def] using h χ.toMul.toAdd

end BialgHom
