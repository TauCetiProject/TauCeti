/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import TauCeti.Data.Finset.Basic

/-!
# Polarization for multilinear maps

The diagonal values of a multilinear map of `ι` arguments already determine its symmetrizations.
This file proves the classical polarization identity, an inclusion-exclusion over the subsets of
`ι`: for a multilinear map `f` of `ι` arguments and a family `m` of arguments,
`∑_{S ⊆ ι} (-1)^{#S} f (∑_{i ∉ S} m i, …, ∑_{i ∉ S} m i) = ∑_{σ} f (m (σ ·))`.
Only the diagonal values of `f` appear on the left, and the right side is the full symmetrization
of `f` at `m`.

Expanding each argument by multilinearity turns the left side into a sum over all functions
`g : ι → ι`, weighted by `∑_{S ⊆ (range g)ᶜ} (-1)^{#S}`, which vanishes unless `g` is onto; the
surviving terms are the permutations. Nothing is inverted along the way, so the identity holds
over an arbitrary ring, commutative or not. This combinatorial step is recorded on its own
(`TauCeti.sum_neg_one_pow_card_smul_sum_piFinset_compl`, a case of the inclusion-exclusion
`TauCeti.sum_neg_one_pow_card_smul_sum_piFinset_compl_eq_sum_surjective` for maps between two
finite types), since it applies equally to a function of
`ι` arguments in a commutative additive monoid that is only additive in each argument, where no
ring acts: such a function is multilinear over `ℕ`, and the expansion still holds. For a symmetric
such function the identity reads `(#ι)! • ρ h = ∑_{I ⊆ ι} (-1)^(#ι + #I) • ρ (∑_{i ∈ I} h i, …)`,
the form in which mixed volumes are polarized.

The instance for the tensor power `⨂[R] (_ : ι), M` is recorded here too: there the diagonal
values are the pure powers `⨂ₜ i, x`, the tensors with the same vector in every slot.

## Main results

* `MultilinearMap.sum_neg_one_pow_card_smul_apply_sum_compl`: the polarization identity for a
  multilinear map.
* `MultilinearMap.eq_zero_of_apply_const_eq_zero`: a symmetric multilinear map into a
  torsion-free group that vanishes on the diagonal is zero.
* `PiTensorProduct.sum_neg_one_pow_card_smul_tprod_sum_compl`: its tensor-power instance, writing
  the full symmetrization of a pure tensor as an alternating sum of pure powers.
* `TauCeti.sum_neg_one_pow_card_smul_sum_piFinset_compl_eq_sum_surjective`: the signed sum of a
  function `F` over the maps `ι → κ` into the complements `Sᶜ` of the subsets `S ⊆ κ` reduces to
  its sum over the surjections.
* `TauCeti.sum_neg_one_pow_card_smul_sum_piFinset_compl`: the signed sum of a function `F` over
  the maps into the complements `Sᶜ` of the subsets `S ⊆ ι` reduces to its sum over the
  permutations of `ι`.
* `TauCeti.factorial_nsmul_eq_sum_neg_one_pow_zsmul`: polarization for a function of `ι`
  arguments in a commutative additive monoid, additive in each argument and symmetric at `h`.
* `TauCeti.map_add_add_sub_map_add_of_map_add`: the explicit three-variable polarization identity
  for an unbundled map `V → V → V → W` additive in each argument, requiring only `[Add V]` and
  `[AddCommGroup W]`.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, Appendix B.1, for the
  polarization argument.
-/

public section

open scoped Finset TensorProduct

universe u v w z

namespace TauCeti

/-- **Three-variable polarization.** For a map `F : V → V → V → W` into an additive commutative
group that is additive in each argument, the alternating combination of its diagonal values on
subsums of `u₁, u₂, u₃` equals the sum of `F` over all six permutations of `(u₁, u₂, u₃)`. -/
theorem map_add_add_sub_map_add_of_map_add {V W : Type*} [Add V] [AddCommGroup W]
    (F : V → V → V → W)
    (h₁ : ∀ a₁ a₂ b c, F (a₁ + a₂) b c = F a₁ b c + F a₂ b c)
    (h₂ : ∀ a b₁ b₂ c, F a (b₁ + b₂) c = F a b₁ c + F a b₂ c)
    (h₃ : ∀ a b c₁ c₂, F a b (c₁ + c₂) = F a b c₁ + F a b c₂) (u₁ u₂ u₃ : V) :
    F (u₁ + u₂ + u₃) (u₁ + u₂ + u₃) (u₁ + u₂ + u₃) -
      F (u₁ + u₂) (u₁ + u₂) (u₁ + u₂) - F (u₁ + u₃) (u₁ + u₃) (u₁ + u₃) -
      F (u₂ + u₃) (u₂ + u₃) (u₂ + u₃) + F u₁ u₁ u₁ + F u₂ u₂ u₂ + F u₃ u₃ u₃ =
      F u₁ u₂ u₃ + F u₁ u₃ u₂ + F u₂ u₁ u₃ + F u₂ u₃ u₁ + F u₃ u₁ u₂ + F u₃ u₂ u₁ := by
  simp only [h₁, h₂, h₃]
  abel

variable {ι : Type w} [DecidableEq ι]

/-- The functions into a fixed finset, as a filter on all functions. -/
private theorem piFinset_const {κ : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] (T : Finset κ) :
    (Fintype.piFinset fun _ : ι => T) =
      {g ∈ (Finset.univ : Finset (ι → κ)) | Finset.image g Finset.univ ⊆ T} := by
  ext g
  simp [Fintype.mem_piFinset, Finset.image_subset_iff]

/-- The subsets whose complement contains a fixed finset are the subsets of its complement. -/
private theorem filter_subset_compl [Fintype ι] (A : Finset ι) :
    {S ∈ (Finset.univ : Finset (Finset ι)) | A ⊆ Sᶜ} = Aᶜ.powerset := by
  ext S
  simp [Finset.mem_powerset, Finset.subset_compl_comm]

/-- **Inclusion-exclusion for surjections.** Summing a function `F` of the maps `g : ι → κ`
over the maps into `Sᶜ`, with the sign `(-1)^{#S}`, and then over all `S ⊆ κ`, leaves exactly
the sum of `F` over the surjections: a map `g` is counted with the weight
`∑_{S ⊆ (range g)ᶜ} (-1)^{#S}`, which is `1` if `g` is onto and `0` otherwise. -/
theorem sum_neg_one_pow_card_smul_sum_piFinset_compl_eq_sum_surjective {κ R N : Type*}
    [Ring R] [AddCommMonoid N] [Module R N] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (F : (ι → κ) → N) :
    ∑ S : Finset κ, (-1 : R) ^ #S • ∑ g ∈ Fintype.piFinset (fun _ : ι => Sᶜ), F g =
      ∑ g : ι → κ with Function.Surjective g, F g := by
  have collapse (g : ι → κ) : (∑ S : Finset κ, if Finset.image g Finset.univ ⊆ Sᶜ then
      (-1 : R) ^ #S • F g else 0) = if Function.Surjective g then F g else 0 := by
    have hiff : (Finset.image g Finset.univ)ᶜ = ∅ ↔ Function.Surjective g := by
      rw [Finset.compl_eq_empty_iff]
      simp [Finset.eq_univ_iff_forall, Function.Surjective]
    rw [← Finset.sum_filter, filter_subset_compl, ← Finset.sum_smul,
      Finset.sum_powerset_neg_one_pow_card_of_ring, if_congr hiff rfl rfl, ite_smul, one_smul,
      zero_smul]
  simp_rw [Finset.smul_sum, piFinset_const, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => collapse g

/-- **The combinatorial core of polarization.** Summing a function `F` of the maps `g : ι → ι`
over the maps into `Sᶜ`, with the sign `(-1)^{#S}`, and then over all `S ⊆ ι`, leaves exactly
the sum of `F` over the permutations of `ι`. This is
`TauCeti.sum_neg_one_pow_card_smul_sum_piFinset_compl_eq_sum_surjective` for the self-maps of `ι`,
where the surjections are the permutations. -/
theorem sum_neg_one_pow_card_smul_sum_piFinset_compl {R N : Type*} [Ring R] [AddCommMonoid N]
    [Module R N] [Fintype ι] (F : (ι → ι) → N) :
    ∑ S : Finset ι, (-1 : R) ^ #S • ∑ g ∈ Fintype.piFinset (fun _ : ι => Sᶜ), F g =
      ∑ σ : Equiv.Perm ι, F σ := by
  rw [sum_neg_one_pow_card_smul_sum_piFinset_compl_eq_sum_surjective]
  refine (Finset.sum_bij (fun (σ : Equiv.Perm ι) _ => (σ : ι → ι))
    (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.surjective⟩)
    (fun σ _ τ _ h => Equiv.coe_fn_injective h) (fun g hg => ?_) fun σ _ => rfl).symm
  exact ⟨Equiv.ofBijective g (Finite.surjective_iff_bijective.mp (Finset.mem_filter.mp hg).2),
    Finset.mem_univ _, rfl⟩

/-- **Polarization for maps additive in each argument.** Let `ρ` be a function of `ι` arguments in
a commutative additive monoid `K`, with values in an additive commutative group, that is additive
in each argument. If `ρ` is invariant under the permutations of the family `h`, then
`(#ι)! • ρ h` is the alternating sum over the subsets `I ⊆ ι` of the diagonal values of `ρ` at
the partial sums `∑_{i ∈ I} h i`, the empty sum included. Since `K` is only a monoid, `ρ` is
multilinear over `ℕ` rather than over a ring. -/
theorem factorial_nsmul_eq_sum_neg_one_pow_zsmul [Fintype ι] {K N : Type*} [AddCommMonoid K]
    [AddCommGroup N] (ρ : (ι → K) → N)
    (hadd : ∀ (h : ι → K) (j : ι) (f g : K),
      ρ (Function.update h j (f + g)) = ρ (Function.update h j f) + ρ (Function.update h j g))
    (h : ι → K) (hsymm : ∀ σ : Equiv.Perm ι, ρ (h ∘ σ) = ρ h) :
    (Fintype.card ι).factorial • ρ h =
      ∑ I : Finset ι, (-1 : ℤ) ^ (Fintype.card ι + #I) • ρ (fun _ => ∑ i ∈ I, h i) := by
  -- `ρ` is additive in each argument, hence `ℕ`-multilinear.
  have hsmul : ∀ (h : ι → K) (j : ι) (c : ℕ) (x : K),
      ρ (Function.update h j (c • x)) = c • ρ (Function.update h j x) := by
    intro h j c x
    induction c with
    | zero => simpa using hadd h j 0 0
    | succ c ih => rw [succ_nsmul, hadd, ih, succ_nsmul]
  -- The structure fields bind their own `DecidableEq ι` instance; `convert` only identifies it
  -- with the section instance used in `hadd` and `hsmul`.
  let F : MultilinearMap (RingHom.id ℕ) (fun _ : ι => K) N :=
    { toFun := ρ
      map_update_add' := fun h j f g => by convert hadd h j f g
      map_update_smul' := fun h j c x => by convert hsmul h j c x }
  have hF : ∀ x, F x = ρ x := fun _ => rfl
  have hsign : ∀ S : Finset ι, (-1 : ℤ) ^ (Fintype.card ι + #Sᶜ) = (-1) ^ #S := fun S => by
    have hS := S.card_le_univ
    rw [Finset.card_compl, show Fintype.card ι + (Fintype.card ι - #S) =
      #S + 2 * (Fintype.card ι - #S) by omega, pow_add, pow_mul]
    simp
  calc (Fintype.card ι).factorial • ρ h = ∑ σ : Equiv.Perm ι, ρ (h ∘ σ) := by
        rw [Finset.sum_congr rfl fun σ _ => hsymm σ, Finset.sum_const, Finset.card_univ,
          Fintype.card_perm]
    _ = ∑ S : Finset ι, (-1 : ℤ) ^ #S • ρ (fun _ => ∑ i ∈ Sᶜ, h i) := by
        rw [← sum_neg_one_pow_card_smul_sum_piFinset_compl (R := ℤ) fun g => ρ (h ∘ g)]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← hF, F.map_sum_finset (fun (_ i : ι) => h i) fun _ => Sᶜ]
        simp only [hF, Function.comp_def]
    _ = _ := Fintype.sum_equiv (compl_involutive.toPerm _) _ _ fun S => by simp [hsign]

end TauCeti

namespace MultilinearMap

variable {R : Type u} {M : Type v} {N : Type z} {ι : Type w}
variable [Ring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
variable [Fintype ι] [DecidableEq ι]

/-- **Polarization.** For a multilinear map of `ι` arguments, the alternating sum over the subsets
`S ⊆ ι` of its value on the constant family `∑_{i ∉ S} m i` is the full symmetrization of its value
on `m`. Only the diagonal values of `f` appear on the left, so they already determine every
symmetrization; over a ring in which `(#ι)!` is invertible they therefore determine `f` on all
symmetric arguments. -/
theorem sum_neg_one_pow_card_smul_apply_sum_compl
    (f : MultilinearMap (RingHom.id R) (fun _ : ι => M) N) (m : ι → M) :
    ∑ S : Finset ι, (-1 : R) ^ #S • f (fun _ => ∑ i ∈ Sᶜ, m i) =
      ∑ σ : Equiv.Perm ι, f fun i => m (σ i) := by
  rw [← TauCeti.sum_neg_one_pow_card_smul_sum_piFinset_compl (R := R) fun g => f fun i => m (g i)]
  exact Finset.sum_congr rfl fun S _ => by
    rw [f.map_sum_finset (fun (_ i : ι) => m i) fun _ => Sᶜ]

omit [Fintype ι] [DecidableEq ι] in
/-- **A symmetric multilinear map vanishing on the diagonal is zero**, when its target has no
additive torsion. By polarization, the full symmetrization `(#ι)! • f m` of a symmetric `f` is an
alternating sum of diagonal values. -/
theorem eq_zero_of_apply_const_eq_zero [Finite ι] [HasUniqueDiv N]
    {f : MultilinearMap (RingHom.id R) (fun _ : ι => M) N}
    (hsymm : ∀ (m : ι → M) (σ : Equiv.Perm ι), f (m ∘ σ) = f m)
    (hdiag : ∀ x : M, f (fun _ => x) = 0) : f = 0 := by
  classical
  have := Fintype.ofFinite ι
  ext m
  have h := f.sum_neg_one_pow_card_smul_apply_sum_compl m
  have hperm : ∑ σ : Equiv.Perm ι, f (fun i => m (σ i)) = ∑ _σ : Equiv.Perm ι, f m :=
    Finset.sum_congr rfl fun σ _ => hsymm m σ
  simp only [hdiag, smul_zero, Finset.sum_const_zero, hperm, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm] at h
  rw [zero_apply, ← nsmul_right_inj (Nat.factorial_ne_zero (Fintype.card ι)), ← h, smul_zero]

end MultilinearMap

namespace PiTensorProduct

variable {R : Type u} {M : Type v} {ι : Type w}
variable [CommRing R] [AddCommMonoid M] [Module R M] [Fintype ι] [DecidableEq ι]

/-- **Polarization for tensor powers.** The full symmetrization of a pure tensor is an alternating
sum of pure powers `⨂ₜ i, x`. -/
theorem sum_neg_one_pow_card_smul_tprod_sum_compl (m : ι → M) :
    ∑ S : Finset ι, (-1 : R) ^ #S • (⨂ₜ[R] (_ : ι), ∑ i ∈ Sᶜ, m i) =
      ∑ σ : Equiv.Perm ι, ⨂ₜ[R] i, m (σ i) :=
  MultilinearMap.sum_neg_one_pow_card_smul_apply_sum_compl (tprod R) m

end PiTensorProduct
