/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Borel
public import TauCeti.Algebra.Lie.KacMoody.Verma.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Character
-- Non-public: `Module.Basis.repr_eq_zero_of_weight_ne`, coordinates of a joint eigenvector.
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis

/-!
# The Verma module of a Kac–Moody algebra is free over `U(n⁻)`

Let `R` be a realization of an integer matrix over a field `K`, with Cartan space `H`, let
`𝔤 = TauCeti.KacMoody.PresentedLieAlgebra R` be the Lie algebra it presents, and let `λ` be a linear
form on `H` vanishing on the kernel of `TauCeti.KacMoody.cartanElement` (for instance any `λ` when
the matrix is a generalized Cartan matrix, by `TauCeti.KacMoody.cartanElement_injective`).

The Verma ideal is the left ideal of `U(𝔤)` induced from the character
`TauCeti.KacMoody.borelCharacter` of the Borel subalgebra `𝔟⁺ = 𝔥 ⊕ n⁺`
(`TauCeti.KacMoody.vermaIdeal_eq_span_range_ι_sub_algebraMap`), so the Verma module `M(λ)` is
`U(𝔤) ⊗_{U(𝔟⁺)} K_λ`. Since `n⁻` is a complement of `𝔟⁺` (the triangular decomposition), the
relative Poincaré–Birkhoff–Witt theorem shows that **`M(λ)` is a free `U(n⁻)`-module of rank one on
its canonical generator `v_λ`**: the map `U(n⁻) → M(λ)`, `y ↦ y · v_λ`, is a linear equivalence
(`TauCeti.KacMoody.universalEnvelopingEquivVermaModule`), with no finiteness or characteristic
assumption. In particular `M(λ) ≠ 0` exactly when `λ` vanishes on the kernel of
`TauCeti.KacMoody.cartanElement` (`TauCeti.KacMoody.vermaGenerator_ne_zero_iff`).

An ordered basis of `n⁻` therefore gives a basis of `M(λ)`, the ordered monomials applied to `v_λ`
(`TauCeti.KacMoody.vermaBasis`). If the basis of `n⁻` consists of root vectors, of roots `w i`,
then the basis vector of exponent `n` is a weight vector of weight `λ + ∑ᵢ nᵢ w i`, and the
dimension of the weight space `M(λ)_μ` is the number of exponents of weight `μ`
(`TauCeti.KacMoody.finrank_weightSpace_vermaModule_eq_natCard`). Over a field of characteristic
zero, `n⁻` is the direct sum of the finite-dimensional root spaces `𝔤_{-α}`, `α ∈ Q₊ \ {0}`, so it
has a basis made of root vectors with `dim 𝔤_{-α}` vectors of root `-α`
(`TauCeti.KacMoody.exists_basis_negativeSubalgebra_mem_rootSpace`). The dimension of `M(λ)_μ` is
then the number of root partitions of `λ - μ`: the ways of writing `λ - μ` as `∑ nₐ,ⱼ α` over the
pairs of a nonzero `α ∈ Q₊` and an index `j < dim 𝔤_{-α}`
(`TauCeti.KacMoody.finrank_weightSpace_vermaModule`). Only the positive roots, the `α` with
`𝔤_{-α} ≠ 0`, carry indices, each as many as its root multiplicity; imaginary roots, whose
multiplicities may exceed one, are counted in the same way.

The argument follows the finite-type freeness `TauCeti.universalEnvelopingEquivVermaModule` of
`TauCeti.Algebra.Lie.HighestWeight.Verma` and the finite-type Verma basis
`TauCeti.vermaBasis` of `TauCeti.Algebra.Lie.HighestWeight.Weight.Verma`.

## Main definitions

* `TauCeti.KacMoody.universalEnvelopingEquivVermaModule`: the linear equivalence `U(n⁻) ≃ M(λ)`,
  `y ↦ y · v_λ`.
* `TauCeti.KacMoody.vermaBasis`: the basis of `M(λ)` made of the ordered monomials in a basis of
  `n⁻` applied to `v_λ`.

## Main results

* `TauCeti.KacMoody.vermaIdeal_eq_span_range_ι_sub_algebraMap`: `M(λ)` is induced from the Borel
  character of weight `λ`.
* `TauCeti.KacMoody.universalEnvelopingEquivVermaModule_apply` and
  `TauCeti.KacMoody.universalEnvelopingEquivVermaModule_mul`: the equivalence is `y ↦ y · v_λ` and
  is `U(n⁻)`-linear.
* `TauCeti.KacMoody.vermaGenerator_ne_zero_iff`: for any integer matrix, `v_λ ≠ 0` exactly when
  `λ` vanishes on the kernel of `TauCeti.KacMoody.cartanElement`.
* `TauCeti.KacMoody.vermaBasis_mem_weightSpace`,
  `TauCeti.KacMoody.weightSpace_vermaModule_eq_span` and
  `TauCeti.KacMoody.finrank_weightSpace_vermaModule_eq_natCard`: for a basis of `n⁻` made of root
  vectors, the basis of `M(λ)` consists of weight vectors and its vectors of weight `μ` span, and
  count the dimension of, `M(λ)_μ`.
* `TauCeti.KacMoody.exists_basis_negativeSubalgebra_mem_rootSpace` and
  `TauCeti.KacMoody.finrank_weightSpace_vermaModule`: in characteristic zero, `dim M(λ)_μ` is the
  number of root partitions of `λ - μ`.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §9.2.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §20.3.
-/

public section

open LieAlgebra LieModule Module UniversalEnvelopingAlgebra

namespace TauCeti.KacMoody

open TauCeti.UniversalEnvelopingAlgebra

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H] {A : Matrix I I ℤ}
  {R : CartanRealization (A.map (Int.cast : ℤ → K)) H} {lam : Module.Dual K H}

local notation "U" => _root_.UniversalEnvelopingAlgebra K (PresentedLieAlgebra R)

local notation "Un⁻" => _root_.UniversalEnvelopingAlgebra K (negativeSubalgebra R)

/-! ## The Verma module is induced from the Borel character -/

section Induced

variable (hlam : LinearMap.ker (cartanElement R) ≤ LinearMap.ker lam)
include hlam

/-- **The Verma ideal is the left ideal induced by the Borel character**: it is generated by the
elements `ι x - χ x` for `x` in the Borel subalgebra `𝔟⁺ = 𝔥 ⊕ n⁺`, where `χ` is the Borel
character `TauCeti.KacMoody.borelCharacter` of weight `lam`. So `M(lam)` is the module
`U(𝔤) ⊗_{U(𝔟⁺)} K_lam` induced from the one-dimensional `𝔟⁺`-module of weight `lam`. -/
theorem vermaIdeal_eq_span_range_ι_sub_algebraMap :
    vermaIdeal R lam = Submodule.span U (Set.range fun x : borelSubalgebra R =>
      (ι K (x : PresentedLieAlgebra R) : U) - algebraMap K U (borelCharacter hlam x)) := by
  refine le_antisymm (vermaIdeal_le_iff R lam |>.mpr ⟨fun x => ?_, fun i => ?_⟩)
    (Submodule.span_le.mpr ?_)
  · exact Submodule.subset_span ⟨⟨cartanElement R x, cartanSubalgebra_le_borelSubalgebra R
      (cartanElement_mem_cartanSubalgebra R x)⟩, by
      dsimp only
      rw [borelCharacter_apply_cartanElement]⟩
  · exact Submodule.subset_span ⟨⟨positiveGenerator R i, positiveSubalgebra_le_borelSubalgebra R
      (positiveGenerator_mem_positiveSubalgebra R i)⟩, by
      dsimp only
      rw [borelCharacter_apply_of_mem_positiveSubalgebra hlam
        (positiveGenerator_mem_positiveSubalgebra R i), map_zero, sub_zero]⟩
  · rintro _ ⟨⟨_, hx⟩, rfl⟩
    obtain ⟨_, hh, p, hp, rfl⟩ := (mem_borelSubalgebra_iff R).1 hx
    obtain ⟨y, rfl⟩ := (mem_cartanSubalgebra_iff R).1 hh
    -- Split the Borel element into its Cartan and positive parts.
    have hχ : borelCharacter hlam ⟨cartanElement R y + p, hx⟩ = lam y := by
      have hsplit : (⟨cartanElement R y + p, hx⟩ : borelSubalgebra R) =
          ⟨cartanElement R y, cartanSubalgebra_le_borelSubalgebra R
            (cartanElement_mem_cartanSubalgebra R y)⟩ +
            ⟨p, positiveSubalgebra_le_borelSubalgebra R hp⟩ :=
        Subtype.ext (by simp)
      rw [hsplit, map_add, borelCharacter_apply_cartanElement,
        borelCharacter_apply_of_mem_positiveSubalgebra hlam hp, add_zero]
    dsimp only
    rw [SetLike.mem_coe, hχ, map_add, add_sub_right_comm]
    exact add_mem (ι_cartanElement_sub_algebraMap_mem_vermaIdeal R lam y)
      (ι_mem_vermaIdeal_of_mem_positiveSubalgebra R lam hp)

/-! ## The Verma module is free of rank one over `U(n⁻)` -/

/-- **The Verma module is a free `U(n⁻)`-module of rank one on its canonical generator**: the map
`U(n⁻) → M(lam)`, `y ↦ y · v_lam`, is a linear equivalence, where `U(n⁻)` acts on `M(lam)` through
the map `U(n⁻) → U(𝔤)` induced by the inclusion of the negative subalgebra. Its value is
`TauCeti.KacMoody.universalEnvelopingEquivVermaModule_apply`, and it intertwines left
multiplication on `U(n⁻)` with the action on `M(lam)`
(`TauCeti.KacMoody.universalEnvelopingEquivVermaModule_mul`). -/
noncomputable def universalEnvelopingEquivVermaModule : Un⁻ ≃ₗ[K] VermaModule R lam :=
  LinearEquiv.ofBijective
    (((cyclicMk (vermaIdeal R lam)).restrictScalars K).comp
      (UniversalEnvelopingAlgebra.map K (negativeSubalgebra R).incl).toLinearMap)
    ⟨(injective_iff_map_eq_zero _).mpr fun y hy ↦ by
      rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply,
        cyclicMk_eq_zero_iff, vermaIdeal_eq_span_range_ι_sub_algebraMap hlam] at hy
      exact (map_mem_span_range_ι_sub_algebraMap_iff_of_isCompl _
        (isCompl_negativeSubalgebra_borelSubalgebra R)).mp hy,
    fun m ↦ by
      obtain ⟨u, rfl⟩ := cyclicMk_surjective _ m
      obtain ⟨y, hy⟩ := exists_sub_map_mem_span_range_ι_sub_algebraMap (borelCharacter hlam)
        (isCompl_negativeSubalgebra_borelSubalgebra R).sup_eq_top u
      rw [← vermaIdeal_eq_span_range_ι_sub_algebraMap hlam, ← cyclicMk_eq_iff] at hy
      exact ⟨y, hy.symm⟩⟩

/-- The equivalence `U(n⁻) ≃ M(lam)` sends `y` to `y · v_lam`. -/
@[simp]
theorem universalEnvelopingEquivVermaModule_apply (y : Un⁻) :
    universalEnvelopingEquivVermaModule hlam y =
      UniversalEnvelopingAlgebra.map K (negativeSubalgebra R).incl y • vermaGenerator R lam := by
  rw [smul_cyclicGenerator]
  -- The forward map is `cyclicMk` after the induced map `U(n⁻) → U(𝔤)`, composed as linear maps.
  exact LinearEquiv.ofBijective_apply _ _

/-- The equivalence `U(n⁻) ≃ M(lam)` sends `1` to the canonical generator `v_lam`. -/
theorem universalEnvelopingEquivVermaModule_one :
    universalEnvelopingEquivVermaModule hlam 1 = vermaGenerator R lam := by
  simp

/-- **The equivalence `U(n⁻) ≃ M(lam)` is `U(n⁻)`-linear**: it carries left multiplication by `y`
on `U(n⁻)` to the action of `y` on `M(lam)`. -/
theorem universalEnvelopingEquivVermaModule_mul (y z : Un⁻) :
    universalEnvelopingEquivVermaModule hlam (y * z) =
      UniversalEnvelopingAlgebra.map K (negativeSubalgebra R).incl y •
        universalEnvelopingEquivVermaModule hlam z := by
  simp [mul_smul]

end Induced

/-- **Nonvanishing of Verma modules, for any integer matrix**: the canonical generator of `M(lam)`
is nonzero exactly when `lam` vanishes on the kernel of `TauCeti.KacMoody.cartanElement`. For a
generalized Cartan matrix that kernel is zero (`TauCeti.KacMoody.cartanElement_injective`), so
every Verma module is nonzero, as `TauCeti.KacMoody.vermaGenerator_ne_zero` also shows. -/
theorem vermaGenerator_ne_zero_iff :
    vermaGenerator R lam ≠ 0 ↔ LinearMap.ker (cartanElement R) ≤ LinearMap.ker lam := by
  refine ⟨fun h x hx => LinearMap.mem_ker.mpr ?_, fun hlam => ?_⟩
  · have hx' := lie_cartanElement_vermaGenerator R lam x
    rw [LinearMap.mem_ker.mp hx, zero_lie] at hx'
    exact (smul_eq_zero.mp hx'.symm).resolve_right h
  · rw [← universalEnvelopingEquivVermaModule_one hlam, LinearEquiv.map_ne_zero_iff]
    -- `U(n⁻)` is nontrivial: its augmentation maps `1` to `1`.
    have := (UniversalEnvelopingAlgebra.lift K
      (0 : LieCharacter K (negativeSubalgebra R))).toRingHom.domain_nontrivial
    exact one_ne_zero

/-! ## The Poincaré–Birkhoff–Witt basis of a Verma module -/

section VermaBasis

variable (hlam : LinearMap.ker (cartanElement R) ≤ LinearMap.ker lam)
  {σ : Type*} [LinearOrder σ] (B : Basis σ K (negativeSubalgebra R))
include hlam

/-- **The Poincaré–Birkhoff–Witt basis of the Verma module** attached to an ordered basis `B` of
the negative subalgebra `n⁻`: the vector of exponent `n` is the ordered monomial of
`Module.Basis.pbwBasis` in `B`, with exponent `n`, applied to the canonical generator `v_lam`
(`TauCeti.KacMoody.vermaBasis_apply`). It is a basis because `M(lam)` is a free `U(n⁻)`-module of
rank one on `v_lam`. -/
noncomputable def vermaBasis : Basis (σ →₀ ℕ) K (VermaModule R lam) :=
  B.pbwBasis.map (universalEnvelopingEquivVermaModule hlam)

/-- The basis vector of exponent `n` is the ordered monomial of exponent `n` in `B`, applied to the
canonical generator. -/
theorem vermaBasis_apply (n : σ →₀ ℕ) :
    vermaBasis hlam B n =
      UniversalEnvelopingAlgebra.map K (negativeSubalgebra R).incl (B.pbwBasis n) •
        vermaGenerator R lam := by
  rw [vermaBasis, Basis.map_apply, universalEnvelopingEquivVermaModule_apply]

omit hlam [LinearOrder σ] in
/-- A product of root vectors, applied to `v_lam`, is a weight vector whose weight is `lam`
shifted by their roots. -/
private theorem prod_smul_vermaGenerator_mem_weightSpace {f : σ → PresentedLieAlgebra R}
    {w : σ → Module.Dual K H} (hf : ∀ i, f i ∈ rootSpace R (w i)) (word : List σ) :
    ((word.map fun i ↦ ι K (f i)).prod : U) • vermaGenerator R lam ∈
      weightSpace R (VermaModule R lam) (lam + (word.map w).sum) := by
  induction word with
  | nil => simpa using vermaGenerator_mem_weightSpace R lam
  | cons i word ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [mul_smul, UniversalEnvelopingAlgebra.cyclicModule_ι_smul]
    convert lie_mem_weightSpace_of_mem_rootSpace (hf i) ih using 2
    abel

/-- **The basis vectors of a Verma module are weight vectors.** If each vector `B i` of the basis
of `n⁻` is a root vector of root `w i`, then the basis vector of exponent `n` has weight
`lam + ∑ᵢ nᵢ w i`. -/
theorem vermaBasis_mem_weightSpace {w : σ → Module.Dual K H}
    (hB : ∀ i, (B i : PresentedLieAlgebra R) ∈ rootSpace R (w i)) (n : σ →₀ ℕ) :
    vermaBasis hlam B n ∈
      weightSpace R (VermaModule R lam) (lam + n.sum fun i k ↦ k • w i) := by
  have hsum : ((n.toMultiset.sort (· ≤ ·)).map w).sum = n.sum fun i k ↦ k • w i := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq, Finsupp.toMultiset_map,
      Finsupp.sum_toMultiset, Finsupp.sum_mapDomain_index (h := fun a k ↦ k • a)
        (fun _ ↦ zero_nsmul _) fun _ _ _ ↦ add_nsmul _ _ _]
  rw [← hsum, vermaBasis_apply, Basis.pbwBasis_apply, UniversalEnvelopingAlgebra.pbwMonomial_def,
    map_list_prod, List.map_map, List.map_map]
  convert prod_smul_vermaGenerator_mem_weightSpace hB (n.toMultiset.sort (· ≤ ·))
  simp [Function.comp_def]

/-- **A weight space of a Verma module is spanned by the basis vectors of that weight.** If each
vector `B i` of the basis of `n⁻` is a root vector of root `w i`, the weight space `M(lam)_mu` is
spanned by the basis vectors whose exponent `n` satisfies `lam + ∑ᵢ nᵢ w i = mu`. -/
theorem weightSpace_vermaModule_eq_span {w : σ → Module.Dual K H}
    (hB : ∀ i, (B i : PresentedLieAlgebra R) ∈ rootSpace R (w i)) (mu : Module.Dual K H) :
    weightSpace R (VermaModule R lam) mu =
      Submodule.span K (vermaBasis hlam B '' {n | lam + (n.sum fun i k ↦ k • w i) = mu}) := by
  set V := vermaBasis hlam B
  refine le_antisymm (fun m hm ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [Basis.mem_span_image]
    intro n hn
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hn
    by_contra hns
    -- The Cartan elements act diagonally in the basis `V`, with the weights of its vectors.
    refine hn (V.repr_eq_zero_of_weight_ne
      (f := fun x : H ↦ toEnd K (PresentedLieAlgebra R) (VermaModule R lam) (cartanElement R x))
      (a := fun n ↦ ⇑(lam + n.sum fun i k ↦ k • w i)) (c := ⇑mu)
      (fun n' x ↦ ?_) (fun x ↦ ?_) fun heq ↦ hns (DFunLike.coe_injective heq))
    · rw [toEnd_apply_apply]
      exact mem_weightSpace_iff.mp (vermaBasis_mem_weightSpace hlam B hB n') x
    · rw [toEnd_apply_apply]
      exact mem_weightSpace_iff.mp hm x
  · rintro _ ⟨n, hn, rfl⟩
    have := vermaBasis_mem_weightSpace hlam B hB n
    rwa [Set.mem_ofPred_eq.mp hn] at this

/-- **The weight multiplicities of a Verma module count exponents.** If each vector `B i` of the
basis of `n⁻` is a root vector of root `w i`, then the weight space `M(lam)_mu` has dimension the
number of exponents `n` with `lam + ∑ᵢ nᵢ w i = mu`. When there are infinitely many such exponents
both sides are `0`. -/
theorem finrank_weightSpace_vermaModule_eq_natCard {w : σ → Module.Dual K H}
    (hB : ∀ i, (B i : PresentedLieAlgebra R) ∈ rootSpace R (w i)) (mu : Module.Dual K H) :
    finrank K (weightSpace R (VermaModule R lam) mu) =
      Nat.card {n : σ →₀ ℕ // lam + (n.sum fun i k ↦ k • w i) = mu} := by
  have hli : LinearIndependent K
      fun n : ({n | lam + (n.sum fun i k ↦ k • w i) = mu} : Set (σ →₀ ℕ)) ↦ vermaBasis hlam B n :=
    (vermaBasis hlam B).linearIndependent.comp _ Subtype.val_injective
  rw [weightSpace_vermaModule_eq_span hlam B hB, Set.image_eq_range, Module.finrank,
    rank_span hli]
  exact Nat.card_range_of_injective hli.injective

end VermaBasis

/-! ## Root partitions -/

section RootPartition

variable [CharZero K]

variable (R) in
/-- **A basis of `n⁻` made of root vectors.** Over a field of characteristic zero, the negative
subalgebra has a basis indexed by the pairs of a nonzero element `α` of the positive root cone `Q₊`
and an index `j < dim 𝔤_{-α}`, whose vector of index `(α, j)` lies in the root space `𝔤_{-α}`. -/
theorem exists_basis_negativeSubalgebra_mem_rootSpace :
    ∃ B : Basis (Σ α : {α : Module.Dual K H // α ∈ R.posRootCone ∧ α ≠ 0},
        Fin (finrank K (rootSpace R (-(α : Module.Dual K H))))) K (negativeSubalgebra R),
      ∀ i, (B i : PresentedLieAlgebra R) ∈ rootSpace R (-(i.1 : Module.Dual K H)) := by
  let S := {α : Module.Dual K H // α ∈ R.posRootCone ∧ α ≠ 0}
  have _ (α : S) : FiniteDimensional K (rootSpace R (-(α : Module.Dual K H))) :=
    finiteDimensional_rootSpace_of_ne_zero R (neg_ne_zero.mpr α.property.2)
  let f (α : S) (j : Fin (finrank K (rootSpace R (-(α : Module.Dual K H))))) :
      PresentedLieAlgebra R := Module.finBasis K (rootSpace R (-(α : Module.Dual K H))) j
  have hspanα (α : S) :
      Submodule.span K (Set.range (f α)) = rootSpace R (-(α : Module.Dual K H)) := by
    have h := Submodule.span_image (s := Set.range
      (Module.finBasis K (rootSpace R (-(α : Module.Dual K H))))) (rootSpace R _).subtype
    rw [← Set.range_comp, (Module.finBasis K _).span_eq, Submodule.map_top,
      Submodule.range_subtype] at h
    exact h
  -- The root spaces of distinct weights are independent, so the root vectors are independent.
  have hindep : iSupIndep fun α : S => rootSpace R (-(α : Module.Dual K H)) :=
    (iSupIndep_rootSpace R).comp (neg_injective.comp Subtype.val_injective)
  have hli : LinearIndependent K
      fun i : (Σ α : S, Fin (finrank K (rootSpace R (-(α : Module.Dual K H))))) => f i.1 i.2 :=
    linearIndependent_iUnion_finite
      (fun α => (Module.finBasis K _).linearIndependent.map' _ (Submodule.ker_subtype _))
      fun α t _ hαt => by
        simp only [hspanα]
        exact hindep.disjoint_biSup hαt
  -- They span `n⁻`, the sum of the root spaces of the negatives of nonzero elements of `Q₊`.
  have hspan : Submodule.span K (Set.range
      fun i : (Σ α : S, Fin (finrank K (rootSpace R (-(α : Module.Dual K H))))) => f i.1 i.2) =
      (negativeSubalgebra R).toSubmodule := by
    rw [negativeSubalgebra_toSubmodule_eq_biSup_rootSpace]
    refine le_antisymm (Submodule.span_le.mpr ?_) (iSup₂_le fun β hβ => ?_)
    · rintro _ ⟨⟨α, j⟩, rfl⟩
      have hα : -(α : Module.Dual K H) ∈
          {α : Module.Dual K H | -α ∈ R.posRootCone ∧ α ≠ 0} :=
        ⟨by simpa using α.property.1, neg_ne_zero.mpr α.property.2⟩
      exact (le_iSup₂_of_le (f := fun β (_ : β ∈ {α : Module.Dual K H |
        -α ∈ R.posRootCone ∧ α ≠ 0}) => rootSpace R β) _ hα le_rfl)
        (Module.finBasis K _ j).property
    · let α : S := ⟨-β, hβ.1, neg_ne_zero.mpr hβ.2⟩
      have hle : Submodule.span K (Set.range (f α)) ≤ Submodule.span K (Set.range
          fun i : (Σ α : S, Fin (finrank K (rootSpace R (-(α : Module.Dual K H))))) =>
            f i.1 i.2) :=
        Submodule.span_mono (Set.range_subset_iff.mpr fun j => ⟨⟨α, j⟩, rfl⟩)
      rwa [hspanα, neg_neg] at hle
  refine ⟨(Basis.span hli).map (LinearEquiv.ofEq _ _ hspan), fun i => ?_⟩
  rw [Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.span_apply]
  exact (Module.finBasis K _ i.2).property

/-- **The weight multiplicities of a Verma module are counted by root partitions**: over a field
of characteristic zero, `dim M(lam)_mu` is the number of ways of writing `lam - mu` as a sum
`∑ nₐ,ⱼ α`, with natural coefficients, over the pairs of a nonzero element `α` of the positive root
cone `Q₊` and an index `j < dim 𝔤_{-α}`. So each `α` is used with as many independent indices as
its root multiplicity. When there are infinitely many such ways both sides are `0`. -/
theorem finrank_weightSpace_vermaModule
    (hlam : LinearMap.ker (cartanElement R) ≤ LinearMap.ker lam) (mu : Module.Dual K H) :
    finrank K (weightSpace R (VermaModule R lam) mu) =
      Nat.card {n : (Σ α : {α : Module.Dual K H // α ∈ R.posRootCone ∧ α ≠ 0},
          Fin (finrank K (rootSpace R (-(α : Module.Dual K H))))) →₀ ℕ //
        (n.sum fun i k ↦ k • (i.1 : Module.Dual K H)) = lam - mu} := by
  obtain ⟨B, hB⟩ := exists_basis_negativeSubalgebra_mem_rootSpace R
  let _ : LinearOrder (Σ α : {α : Module.Dual K H // α ∈ R.posRootCone ∧ α ≠ 0},
      Fin (finrank K (rootSpace R (-(α : Module.Dual K H))))) :=
    IsWellOrder.linearOrder WellOrderingRel
  rw [finrank_weightSpace_vermaModule_eq_natCard hlam B
    (w := fun i => -(i.1 : Module.Dual K H)) hB mu]
  -- The weight `lam + ∑ nᵢ (-αᵢ)` is `mu` exactly when `∑ nᵢ αᵢ = lam - mu`.
  refine Nat.card_congr (Equiv.subtypeEquivRight fun n => ?_)
  simp only [Finsupp.sum, smul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  constructor
  · rintro rfl
    abel
  · intro h
    rw [h]
    abel

end RootPartition

end TauCeti.KacMoody
