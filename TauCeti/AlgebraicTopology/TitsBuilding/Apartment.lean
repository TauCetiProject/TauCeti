/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.Reduced
public import TauCeti.AlgebraicTopology.TitsBuilding.SteinbergModule
public import TauCeti.LinearAlgebra.Basis.Flag

/-!
# Apartment classes in the Steinberg module

Let `V` be a vector space of dimension `n + 1` over a division ring `K`, and let `b` be a basis of
`V` indexed by `Fin (n + 1)`. The proper nonzero subspaces spanned by subsets of `b` form a
triangulated `(n - 1)`-sphere in the Tits building of `V`, the *apartment* of `b`. Its maximal
simplices are the flags of the reorderings of `b`, and its fundamental cycle is

`∑ π, sign(π) • [flag of b reordered by π]`,

a cycle of degree `n` in the augmented chain complex of the building (of degree `n - 1` in the usual
grading). Its homology class is the *apartment class* `[b] : R ⟶ St(V; R)`.

The apartment class depends only on the lines spanned by the vectors of `b`, changes by the sign
under a permutation of `b`, and is carried by a semilinear equivalence `e` to the apartment class
of `e ∘ b`. It is a split monomorphism, because every chain of more than `n` proper nonzero
subspaces has a repetition, so that the coefficient of the flag of `b` vanishes on boundaries. In
particular `[b]` is not zero when `R` is not. For `n = 0` the sum consists of the empty flag, and
the apartment class is the identification of the coefficients with the Steinberg module of a line.

The theorem of Solomon and Tits says in addition that the apartment classes generate the Steinberg
module; this is not proved here.

## Main declarations

* `Module.Basis.properFlag`: the chain of proper nonzero subspaces of the flag of a basis.
* `TauCeti.titsBuilding.apartmentChain`: the fundamental chain of an apartment.
* `TauCeti.steinbergModule.apartmentClass`: the class of an apartment in the Steinberg module.
* `TauCeti.steinbergModule.apartmentClass_congr`: it depends only on the lines of the basis.
* `TauCeti.steinbergModule.apartmentClass_reindex`: permuting the basis multiplies it by the sign.
* `TauCeti.steinbergModule.apartmentClass_congr_hom`: equivariance under semilinear equivalences.
* `TauCeti.steinbergModule.representation_apartmentClass`: equivariance for the representation.
* `TauCeti.steinbergModule.apartmentClass_eq_isoOfRankLeOne_hom`: the apartment class of a line.

## References

* L. Solomon, *The Steinberg character of a finite group with BN-pair*, Theory of Finite Groups
  (Harvard, 1968), 213–221.
* A. Putman, D. Studenmund, *The dualizing module and top-dimensional cohomology group of
  `GLₙ(𝒪)`*, Math. Z. 300 (2022), 1–31, Section 1.
-/

public section

noncomputable section

open CategoryTheory Limits Module Equiv

universe v v' u' w

namespace Module.Basis

variable {K : Type*} {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {n : ℕ}

/-- The flag of a basis `b₀, …, bₙ`, without its first and last terms `0` and `V`: the chain of the
nonzero proper subspaces `⟨b₀, …, bᵢ⟩` for `i < n`. -/
def properFlag (b : Basis (Fin (n + 1)) K V) : Fin n →o TauCeti.ProperPart (Submodule K V) where
  toFun i := ⟨b.flag i.castSucc.succ,
    b.flag_zero.symm.trans_ne (b.flag_strictMono (Fin.succ_pos _)).ne |>.symm,
    b.flag_last.symm.trans_ne (b.flag_strictMono <| Fin.succ_last n ▸
      Fin.succ_lt_succ_iff.2 (Fin.castSucc_lt_last i)).ne' |>.symm⟩
  monotone' _ _ h := b.flag_mono (Fin.succ_le_succ_iff.2 (Fin.castSucc_le_castSucc_iff.2 h))

@[simp]
lemma coe_properFlag_apply (b : Basis (Fin (n + 1)) K V) (i : Fin n) :
    (b.properFlag i : Submodule K V) = b.flag i.castSucc.succ := (rfl)

/-- Exchanging the basis vectors `bᵢ` and `bᵢ₊₁` changes only the `i`-th subspace of the flag. -/
lemma properFlag_reindex_swap (b : Basis (Fin (n + 1)) K V) {i j : Fin n} (h : j ≠ i) :
    (b.reindex (swap i.castSucc i.succ)).properFlag j = b.properFlag j := by
  ext1
  refine b.flag_reindex_eq fun l ↦ ?_
  rw [Equiv.swap_apply_def]
  simp only [Fin.ext_iff, Fin.lt_def] at *
  split_ifs <;> simp at * <;> lia

/-- The chain of proper subspaces of a basis determines its flag. -/
lemma properFlag_inj {b b' : Basis (Fin (n + 1)) K V} :
    b.properFlag = b'.properFlag ↔ b.flag = b'.flag := by
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ by ext i : 3; simp [h]⟩
  induction k using Fin.cases with
  | zero => simp
  | succ k =>
    induction k using Fin.lastCases with
    | last => simp
    | cast i => simpa using congrArg (fun s ↦ (s i : Submodule K V)) h

/-- The proper subspaces in the flag of a basis are pairwise distinct. -/
lemma properFlag_strictMono (b : Basis (Fin (n + 1)) K V) : StrictMono b.properFlag :=
  fun _ _ h ↦ b.flag_strictMono (Fin.succ_lt_succ_iff.2 (Fin.castSucc_lt_castSucc_iff.2 h))

end Module.Basis

namespace TauCeti

variable {K L : Type*} [DivisionRing K] [DivisionRing L] {V W : Type v}
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
  {σ : K →+* L} {σ' : L →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  {A : Type u'} [Category.{v'} A] [HasCoproducts.{v} A] [Preadditive A] (R : A) {n : ℕ}

namespace titsBuilding

/-- The fundamental chain of the apartment of a basis `b` of an `n + 1`-dimensional space: the
alternating sum of the flags of the reorderings of `b`, in degree `n` of the augmented chain complex
of the Tits building. It is a cycle by `TauCeti.titsBuilding.apartmentChain_d`. -/
def apartmentChain (b : Basis (Fin (n + 1)) K V) :
    R ⟶ ((titsBuilding K V).augmentedChainComplex R).X n :=
  ∑ π : Perm (Fin (n + 1)), (Perm.sign π : ℤ) • nerve.ιChain (b.reindex π).properFlag

lemma apartmentChain_def (b : Basis (Fin (n + 1)) K V) :
    apartmentChain R b =
      ∑ π : Perm (Fin (n + 1)), (Perm.sign π : ℤ) • nerve.ιChain (b.reindex π).properFlag := (rfl)

/-- The fundamental chain of an apartment depends only on the lines spanned by the basis
vectors. -/
lemma apartmentChain_congr {b b' : Basis (Fin (n + 1)) K V} (h : ∀ i, K ∙ b i = K ∙ b' i) :
    apartmentChain R b = apartmentChain R b' := by
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have : (b.reindex π).properFlag = (b'.reindex π).properFlag := by
    ext i : 3
    simp [Basis.flag_congr (b := b.reindex π) (b' := b'.reindex π) fun i ↦ by simp [h]]
  rw [this]

/-- Permuting a basis multiplies the fundamental chain of its apartment by the sign. -/
lemma apartmentChain_reindex (b : Basis (Fin (n + 1)) K V) (π : Perm (Fin (n + 1))) :
    apartmentChain R (b.reindex π) = (Perm.sign π : ℤ) • apartmentChain R b := by
  rw [apartmentChain_def, apartmentChain_def, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight π) _ _ fun τ ↦ ?_
  have : (b.reindex π).reindex τ = b.reindex (τ * π) := by ext; simp [Perm.mul_def]
  rw [this, smul_smul, Equiv.coe_mulRight, Perm.sign_mul, mul_comm (Perm.sign τ), Units.val_mul,
    ← mul_assoc, Int.units_coe_mul_self, one_mul]

/-- A semilinear equivalence `e` carries the fundamental chain of the apartment of `b` to that of
the apartment of `e ∘ b`. -/
@[reassoc (attr := simp)]
lemma apartmentChain_map (b : Basis (Fin (n + 1)) K V) (e : V ≃ₛₗ[σ] W) :
    apartmentChain R b ≫ (SSet.augmentedChainComplexMap (congr e).hom R).f n =
      apartmentChain R (b.mapₛₗ e) := by
  simp only [apartmentChain_def, congr_hom, Preadditive.sum_comp, Preadditive.zsmul_comp,
    nerve.ιChain_map_f]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  congr 2
  ext i : 3
  have : (b.mapₛₗ e).reindex π = (b.reindex π).mapₛₗ e := by ext; simp
  simp [this, Basis.flag_mapₛₗ]

/-- The fundamental chain of an apartment is a cycle. -/
@[reassoc (attr := simp)]
lemma apartmentChain_d (b : Basis (Fin (n + 1)) K V) (j : ℕ) :
    apartmentChain R b ≫ ((titsBuilding K V).augmentedChainComplex R).d n j = 0 := by
  by_cases hj : (ComplexShape.down ℕ).Rel n j
  swap
  · rw [HomologicalComplex.shape _ _ _ hj, comp_zero]
  obtain rfl : j + 1 = n := hj
  simp only [apartmentChain_def, Preadditive.sum_comp, Preadditive.zsmul_comp, nerve.ιChain_d,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hflag (π : Perm (Fin (j + 1 + 1))) :
      (b.reindex (swap i.castSucc i.succ * π)).properFlag.comp i.succAboveOrderEmb.toOrderHom =
        (b.reindex π).properFlag.comp i.succAboveOrderEmb.toOrderHom := by
    have h : b.reindex (swap i.castSucc i.succ * π) =
        (b.reindex π).reindex (swap i.castSucc i.succ) := by ext; simp [Perm.mul_def]
    ext l : 2
    simpa [h] using (b.reindex π).properFlag_reindex_swap (i.succAbove_ne l)
  -- The faces omitting the `i`-th subspace cancel in pairs: exchanging the basis vectors
  -- `i` and `i + 1` changes only that subspace.
  refine Finset.sum_ninvolution (fun π ↦ swap i.castSucc i.succ * π) (fun π ↦ ?_) (fun π _ h ↦ ?_)
    (fun _ ↦ Finset.mem_univ _) fun π ↦ by simp [← mul_assoc]
  · simp [hflag, Perm.sign_mul, Perm.sign_swap (Fin.castSucc_lt_succ (i := i)).ne]
  · exact (Fin.castSucc_lt_succ (i := i)).ne (swap_eq_one_iff.1 (mul_eq_right.1 h))

/-- The coefficient of the flag of `b` in the fundamental chain of its apartment is one. -/
@[reassoc]
lemma apartmentChain_chainCoord (b : Basis (Fin (n + 1)) K V) :
    apartmentChain R b ≫ nerve.chainCoord b.properFlag = 𝟙 R := by
  rw [apartmentChain_def, Preadditive.sum_comp, Fintype.sum_eq_single 1 fun π hπ ↦ ?_]
  · simp [Perm.one_def]
  · rw [Preadditive.zsmul_comp, nerve.ιChain_chainCoord_of_ne, smul_zero]
    simpa [Basis.properFlag_inj] using hπ

/-- A chain of nonzero proper subspaces of an `n + 1`-dimensional space with `n + 1` terms has a
repetition. -/
lemma not_strictMono_of_basis (b : Basis (Fin (n + 1)) K V)
    (s : Fin (n + 1) →o ProperPart (Submodule K V)) : ¬ StrictMono s := by
  intro hs
  have := Module.Finite.of_basis b
  have h (i : Fin (n + 1)) : (i : ℕ) < finrank K (s i : Submodule K V) := by
    induction i using Fin.induction with
    | zero => exact Submodule.one_le_finrank_iff.2 (s 0).property.left
    | succ i ih =>
      have := Submodule.finrank_lt_finrank_of_lt (hs i.castSucc_lt_succ)
      simp at ih ⊢
      lia
  have h₁ := h (Fin.last n)
  have h₂ := Submodule.finrank_lt (s (Fin.last n)).property.right
  rw [finrank_eq_card_basis b, Fintype.card_fin] at h₂
  simp at h₁
  lia

end titsBuilding

namespace steinbergModule

variable [CategoryWithHomology A]

/-- The class of the apartment of a basis of `V` in the Steinberg module of `V`, given on
coefficients: when `R` is a module, the class with coefficient `r` is the value at `r`. -/
def apartmentClass (b : Basis (Fin (n + 1)) K V) : R ⟶ steinbergModule K V R :=
  ((titsBuilding K V).augmentedChainComplex R).liftCycles (titsBuilding.apartmentChain R b) _ rfl
      (titsBuilding.apartmentChain_d R b _) ≫
    ((titsBuilding K V).augmentedChainComplex R).homologyπ n ≫
      (homologyIso R (by simp [finrank_eq_card_basis b])).inv

/-- The apartment class is the homology class of the fundamental chain of the apartment. -/
@[reassoc]
lemma apartmentClass_homologyIso_hom (b : Basis (Fin (n + 1)) K V) (h : finrank K V - 1 = n) :
    apartmentClass R b ≫ (homologyIso R h).hom =
      ((titsBuilding K V).augmentedChainComplex R).liftCycles (titsBuilding.apartmentChain R b) _
          rfl (titsBuilding.apartmentChain_d R b _) ≫
        ((titsBuilding K V).augmentedChainComplex R).homologyπ n := by
  simp [apartmentClass]

/-- The apartment class depends only on the lines spanned by the basis vectors. -/
lemma apartmentClass_congr {b b' : Basis (Fin (n + 1)) K V} (h : ∀ i, K ∙ b i = K ∙ b' i) :
    apartmentClass R b = apartmentClass R b' := by
  simp only [apartmentClass, titsBuilding.apartmentChain_congr R h]

/-- Rescaling the basis vectors does not change the apartment class. -/
@[simp]
lemma apartmentClass_unitsSMul (b : Basis (Fin (n + 1)) K V) (c : Fin (n + 1) → Kˣ) :
    apartmentClass R (b.unitsSMul c) = apartmentClass R b :=
  apartmentClass_congr R fun i ↦ by
    rw [Basis.unitsSMul_apply, Submodule.span_singleton_group_smul_eq]

/-- Permuting a basis multiplies its apartment class by the sign. -/
lemma apartmentClass_reindex (b : Basis (Fin (n + 1)) K V) (π : Perm (Fin (n + 1))) :
    apartmentClass R (b.reindex π) = (Perm.sign π : ℤ) • apartmentClass R b := by
  rw [apartmentClass, apartmentClass, ← Preadditive.zsmul_comp]
  congr 1
  simp [← cancel_mono (HomologicalComplex.iCycles _ _), titsBuilding.apartmentChain_reindex]

/-- A semilinear equivalence `e` carries the apartment class of `b` to that of `e ∘ b`. -/
@[reassoc (attr := simp)]
lemma apartmentClass_congr_hom (b : Basis (Fin (n + 1)) K V) (e : V ≃ₛₗ[σ] W) :
    apartmentClass R b ≫ (congr R e).hom = apartmentClass R (b.mapₛₗ e) := by
  have hW : finrank L W - 1 = n := by simp [finrank_eq_card_basis (b.mapₛₗ e)]
  have hV : finrank K V - 1 = n := by simp [finrank_eq_card_basis b]
  rw [← cancel_mono (homologyIso R hW).hom, Category.assoc, congr_hom_homologyIso_hom,
    apartmentClass_homologyIso_hom, apartmentClass_homologyIso_hom_assoc R b hV,
    HomologicalComplex.homologyπ_naturality, HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  simp only [titsBuilding.apartmentChain_map]

/-- The apartment class is a split monomorphism: the coefficient of the flag of the basis descends
to homology and retracts it. -/
instance (b : Basis (Fin (n + 1)) K V) : IsSplitMono (apartmentClass R b) := by
  have h : finrank K V - 1 = n := by simp [finrank_eq_card_basis b]
  refine ⟨⟨⟨(homologyIso R h).hom ≫ HomologicalComplex.homologyι _ n ≫
    HomologicalComplex.descOpcycles _ (nerve.chainCoord b.properFlag) (n + 1) (by simp)
      (nerve.d_chainCoord b.properFlag_strictMono (titsBuilding.not_strictMono_of_basis b)), ?_⟩⟩⟩
  rw [apartmentClass_homologyIso_hom_assoc]
  simp [titsBuilding.apartmentChain_chainCoord]

/-- The apartment class of a basis of a line is the identification of the coefficients with the
Steinberg module of the line. -/
lemma apartmentClass_eq_isoOfRankLeOne_hom (b : Basis (Fin 1) K V) (h : Module.rank K V ≤ 1) :
    apartmentClass R b = (isoOfRankLeOne R h).hom := by
  have h' : finrank K V - 1 = 0 := by simp [finrank_eq_card_basis b]
  rw [← cancel_mono (homologyIso R h').hom, isoOfRankLeOne_hom_homologyIso_hom,
    apartmentClass_homologyIso_hom, SSet.augmentedHomologyZeroπ_def, ← Category.assoc]
  congr 1
  simp [← cancel_mono (HomologicalComplex.iCycles _ _), titsBuilding.apartmentChain_def,
    nerve.ιChain_zero, ChainComplex.cycles₀Iso]

/-- A linear automorphism `e` of `V` carries the apartment class of `b` with coefficient `r` to that
of `e ∘ b`. -/
lemma representation_apartmentClass {k : Type*} [CommRing k] {M : ModuleCat.{w} k}
    [HasCoproducts.{v} (ModuleCat.{w} k)] (e : V ≃ₗ[K] V) (b : Basis (Fin (n + 1)) K V) (r : M) :
    representation M e (apartmentClass M b r) = apartmentClass M (b.map e) r := by
  have h : b.map e = b.mapₛₗ e := by ext; simp
  rw [representation_apply, h, ← apartmentClass_congr_hom, ModuleCat.comp_apply]

end steinbergModule

end TauCeti
