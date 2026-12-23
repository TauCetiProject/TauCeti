/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.BaseChange.Enveloping
public import TauCeti.Algebra.Lie.Current.Completion

/-!
# Extension of scalars for the completed enveloping algebra

Let `Φ` be an invariant symmetric bilinear form on a Lie algebra `L` over a commutative ring `R`,
let `a ∈ R`, and let `Û = lim_n U / I_n` be the completed enveloping algebra of the residue central
extension of `Φ` at the central value `a` (`TauCeti.CurrentAlgebra.CompletedEnveloping`). Let `S`
be a commutative `R`-algebra which is finite projective as an `R`-module, and let `Û_S` be the
completed enveloping algebra of the extended form `Φ_S` on `S ⊗[R] L` at the image of `a`. This
file constructs the isomorphism of `S`-algebras

`S ⊗[R] Û ≃ Û_S`

(`TauCeti.CurrentAlgebra.completedEnvelopingBaseChangeEquiv`). For instance, if `R = k` is a field,
`S` can be any finite-dimensional commutative `k`-algebra, such as an Artinian local one, and the
completed enveloping algebra with coefficients in `S` is `S ⊗[k] Û`.

The isomorphism extends the comparison of enveloping algebras
(`TauCeti.CurrentAlgebra.envelopingBaseChangeEquiv`), is the only homomorphism of `S`-algebras which
does so and is continuous on `Û`, and matches the kernels of the projections to `U / I_n`. On a
smooth module `M` over the enveloping algebra over `S`, the action of `Û_S` is determined through
it by the action of `Û` on `M` and the scalars of `S`.

Finiteness and projectivity of `S` are used to exchange the tensor product with the inverse limit;
see `TauCeti.Algebra.Category.ModuleCat.Tower.BaseChange` for the comparison of completions along
left ideals. The hypotheses are stated as `Module.FinitePresentation R S` and
`Module.Projective R S`; a finite projective module is finitely presented by
`Module.finitePresentation_of_projective`.

## Main definitions

* `TauCeti.CurrentAlgebra.completedEnvelopingBaseChangeEquiv`: the isomorphism `S ⊗[R] Û ≃ₐ[S] Û_S`.

## Main results

* `TauCeti.CurrentAlgebra.limπ_completedEnvelopingBaseChangeEquiv_tmul`: its coordinates.
* `TauCeti.CurrentAlgebra.completedEnvelopingBaseChangeEquiv_mem_completedOrderLeftIdeal_iff`: it
  matches the kernels of the projections to `U / I_n`.
* `TauCeti.CurrentAlgebra.eq_completedEnvelopingBaseChangeEquiv`: its uniqueness.
* `TauCeti.CurrentAlgebra.limSmul_completedEnvelopingBaseChangeEquiv_tmul`: its compatibility with
  the actions on smooth modules.
* `TauCeti.CurrentAlgebra.eq_limSmul_completedEnvelopingBaseChangeEquiv_of_isLocallyConstant`: the
  uniqueness of the action of `S ⊗[R] Û` on a smooth module.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §2.1.2 and §3.2.1, for the completion
  `lim_N U / I_N` of the enveloping algebra of an affine Kac--Moody algebra at a fixed level.
-/

public section

noncomputable section

open TensorProduct TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement)

namespace TauCeti.CurrentAlgebra

variable {R L : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S] [LieRing L]
  [LieAlgebra R L] (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : R)
  [Module.FinitePresentation R S] [Module.Projective R S]

-- The extension `Φ_S` of the form to `S ⊗[R] L`, its invariance and its symmetry.
local notation "ΦS" => LinearMap.BilinForm.baseChange S Φ
local notation "hΦS" => LinearMap.BilinForm.lieInvariant.baseChange S hΦ
local notation "hΦsS" => Iff.mpr LinearMap.BilinForm.isSymm_iff
  (LinearMap.BilinForm.IsSymm.baseChange S (Iff.mp LinearMap.BilinForm.isSymm_iff hΦs))
local notation "aS" => algebraMap R S a
-- The enveloping algebras at the central value `a` and the comparison between them.
local notation "UR" => CentralQuotient R (centralElement (twoCocycleOfBilinear R L Φ hΦ hΦs)) a
local notation "US" => CentralQuotient S
  (centralElement (twoCocycleOfBilinear S (S ⊗[R] L) ΦS hΦS hΦsS)) aS
local notation "eU" => envelopingBaseChangeEquiv S Φ hΦ hΦs a

/-- **The completed enveloping algebra commutes with finite projective coefficient extension**:
the isomorphism of `S`-algebras `S ⊗[R] Û ≃ Û_S`, where `Û_S` is the completed enveloping algebra
of the extension of `Φ` to `S ⊗[R] L` at the image of `a`. It sends `s ⊗ x` to `s` times the image
of `x` under the map of completions induced by `U → U_S`. -/
def completedEnvelopingBaseChangeEquiv :
    S ⊗[R] CompletedEnveloping Φ hΦ hΦs a ≃ₐ[S] CompletedEnveloping ΦS hΦS hΦsS aS :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
    (ModuleTower.limBaseChangeEquiv (orderLeftIdeal_natCast_antitone Φ hΦ hΦs a)
      (orderLeftIdeal_natCast_antitone ΦS hΦS hΦsS aS) eU
      fun n ↦ orderLeftIdeal_baseChange S Φ hΦ hΦs a n)
    (fun s t x y ↦ by
      rw [ModuleTower.coe_limBaseChangeEquiv]
      exact ModuleTower.limBaseChange_tmul_limMul _ _ _
        (exists_forall_mul_mem_orderLeftIdeal_natCast Φ hΦ hΦs a)
        (exists_forall_mul_mem_orderLeftIdeal_natCast ΦS hΦS hΦsS aS) s t x y)
    (by
      rw [ModuleTower.coe_limBaseChangeEquiv]
      exact (ModuleTower.limBaseChange_tmul_toLimQuotients _ _ _ 1 1).trans
        (congrArg _ (map_one eU)))

/-- The comparison of completions is the general comparison `TauCeti.ModuleTower.limBaseChange` of
completions along left ideals. -/
private theorem completedEnvelopingBaseChangeEquiv_apply
    (z : S ⊗[R] CompletedEnveloping Φ hΦ hΦs a) :
    completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a z =
      ModuleTower.limBaseChange (orderLeftIdeal_natCast_antitone ΦS hΦS hΦsS aS) eU
        (fun n ↦ orderLeftIdeal_baseChange S Φ hΦ hΦs a n) z := by
  rw [completedEnvelopingBaseChangeEquiv,
    Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct_apply,
    ModuleTower.coe_limBaseChangeEquiv]

/-- The comparison of completions extends the comparison of enveloping algebras, along the
canonical maps `U → Û`. -/
@[simp]
theorem completedEnvelopingBaseChangeEquiv_tmul_toLimQuotients (s : S) (b : UR) :
    completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a
        (s ⊗ₜ ModuleTower.toLimQuotients _ (orderLeftIdeal_natCast_antitone Φ hΦ hΦs a) b) =
      ModuleTower.toLimQuotients _ (orderLeftIdeal_natCast_antitone ΦS hΦS hΦsS aS)
        (envelopingBaseChangeHom S Φ hΦ hΦs a (s ⊗ₜ b)) := by
  rw [completedEnvelopingBaseChangeEquiv_apply, ModuleTower.limBaseChange_tmul_toLimQuotients,
    envelopingBaseChangeEquiv_apply]

/-- The inverse comparison of completions extends the inverse comparison of enveloping algebras. -/
@[simp]
theorem completedEnvelopingBaseChangeEquiv_symm_toLimQuotients (s : S) (b : UR) :
    (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).symm
        (ModuleTower.toLimQuotients _ (orderLeftIdeal_natCast_antitone ΦS hΦS hΦsS aS)
          (envelopingBaseChangeHom S Φ hΦ hΦs a (s ⊗ₜ b))) =
      s ⊗ₜ ModuleTower.toLimQuotients _ (orderLeftIdeal_natCast_antitone Φ hΦ hΦs a) b := by
  rw [AlgEquiv.symm_apply_eq, completedEnvelopingBaseChangeEquiv_tmul_toLimQuotients]

variable {S Φ hΦ hΦs a}

/-- **The coordinates of the comparison of completions**: if `b` represents the `n`-th coordinate of
`x`, then the image of `s ⊗ b` represents that of the image of `s ⊗ x`. -/
theorem limπ_completedEnvelopingBaseChangeEquiv_tmul (s : S)
    {x : CompletedEnveloping Φ hΦ hΦs a} {n : ℕ} {b : UR}
    (hb : ModuleTower.quotientsπ _ (orderLeftIdeal_natCast_antitone Φ hΦ hΦs a) n b =
      (orderQuotientTower Φ hΦ hΦs a).limπ n x) :
    (orderQuotientTower ΦS hΦS hΦsS aS).limπ n
        (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a (s ⊗ₜ x)) =
      ModuleTower.quotientsπ _ (orderLeftIdeal_natCast_antitone ΦS hΦS hΦsS aS) n
        (envelopingBaseChangeHom S Φ hΦ hΦs a (s ⊗ₜ b)) := by
  rw [completedEnvelopingBaseChangeEquiv_apply, ← envelopingBaseChangeEquiv_apply]
  exact ModuleTower.limπ_limBaseChange_tmul _ _ _ s hb

/-- **The comparison of completions matches the left ideals**: the kernel of the projection to
`U / I_n` over `S` is the extension of scalars of the kernel of the projection over `R`. -/
theorem completedEnvelopingBaseChangeEquiv_mem_completedOrderLeftIdeal_iff {n : ℕ}
    {z : S ⊗[R] CompletedEnveloping Φ hΦ hΦs a} :
    completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a z ∈
        completedOrderLeftIdeal ΦS hΦS hΦsS aS n ↔
      z ∈ ((completedOrderLeftIdeal Φ hΦ hΦs a n).restrictScalars R).baseChange S := by
  rw [mem_completedOrderLeftIdeal, completedEnvelopingBaseChangeEquiv_apply]
  -- The two kernels are the same `R`-submodule, seen as left ideals over `Û` and over `U`.
  have h : (completedOrderLeftIdeal Φ hΦ hΦs a n).restrictScalars R =
      (LinearMap.ker ((orderQuotientTower Φ hΦ hΦs a).limπ n)).restrictScalars R :=
    Submodule.ext fun _ ↦ mem_completedOrderLeftIdeal
  rw [h]
  exact ModuleTower.limπ_limBaseChange_eq_zero_iff
    (orderLeftIdeal_natCast_antitone ΦS hΦS hΦsS aS) eU
    fun n ↦ orderLeftIdeal_baseChange S Φ hΦ hΦs a n

variable (S Φ hΦ hΦs a)

/-- The comparison of completions is continuous on `Û`. -/
theorem continuous_completedEnvelopingBaseChangeEquiv_tmul (s : S) :
    Continuous fun x : CompletedEnveloping Φ hΦ hΦs a ↦
      completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a (s ⊗ₜ x) := by
  simp only [completedEnvelopingBaseChangeEquiv_apply]
  exact ModuleTower.continuous_limBaseChange_tmul _ _ _ s

variable {S Φ hΦ hΦs a}

/-- **Uniqueness of the comparison of completions.** A homomorphism of `S`-algebras `S ⊗[R] Û → Û_S`
which is continuous on `Û` and extends the comparison of enveloping algebras is
`TauCeti.CurrentAlgebra.completedEnvelopingBaseChangeEquiv`. -/
theorem eq_completedEnvelopingBaseChangeEquiv
    {g : S ⊗[R] CompletedEnveloping Φ hΦ hΦs a →ₐ[S] CompletedEnveloping ΦS hΦS hΦsS aS}
    (hg : Continuous fun x : CompletedEnveloping Φ hΦ hΦs a ↦ g (1 ⊗ₜ x))
    (h : ∀ b : UR, g (1 ⊗ₜ toCompletedEnveloping Φ hΦ hΦs a b) =
      toCompletedEnveloping ΦS hΦS hΦsS aS (envelopingBaseChangeHom S Φ hΦ hΦs a (1 ⊗ₜ b))) :
    g = completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a := by
  -- An algebra morphism over `S` is determined on the elements `1 ⊗ x`.
  suffices h' : ∀ x, g (1 ⊗ₜ x) = completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a (1 ⊗ₜ x) by
    refine AlgHom.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul s x =>
      rw [← mul_one s, ← smul_eq_mul, ← smul_tmul', map_smul, map_smul, h' x]
      rfl
    | add z w hz hw => rw [map_add, map_add, hz, hw]
  intro x
  refine congrFun ((denseRange_toCompletedEnveloping Φ hΦ hΦs a).equalizer hg
    (continuous_completedEnvelopingBaseChangeEquiv_tmul S Φ hΦ hΦs a 1) (funext fun b ↦ ?_)) x
  simp only [Function.comp_apply]
  rw [h, coe_toCompletedEnveloping, coe_toCompletedEnveloping,
    completedEnvelopingBaseChangeEquiv_tmul_toLimQuotients]

/-- **The comparison is compatible with the actions on smooth modules.** Let `M` be a smooth module
over the enveloping algebra over `S`. The image of `s ⊗ x` acts on `M` as `x` followed by `s`, where
`x` acts on `M` as a smooth module over the enveloping algebra over `R`. -/
theorem limSmul_completedEnvelopingBaseChangeEquiv_tmul {M : ModuleCat US}
    (hM : smoothModules (fun n : ℕ ↦ orderLeftIdeal ΦS hΦS hΦsS aS n) M)
    (hM' : smoothModules (fun n : ℕ ↦ orderLeftIdeal Φ hΦ hΦs a n)
      ((ModuleCat.restrictScalars (ModuleTower.baseChangeRingHom eU)).obj M))
    (s : S) (x : CompletedEnveloping Φ hΦ hΦs a) (m : M) :
    ModuleTower.limSmul hM (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a (s ⊗ₜ x)) m =
      algebraMap S US s • (ModuleTower.limSmul
        (M := (ModuleCat.restrictScalars (ModuleTower.baseChangeRingHom eU)).obj M)
          hM' x m : M) := by
  rw [completedEnvelopingBaseChangeEquiv_apply]
  exact ModuleTower.limSmul_limBaseChange_tmul _ _ _ hM hM' s x m

/-- **Uniqueness of the action on a smooth module.** Let `M` be a smooth module over the enveloping
algebra over `S`, and `m` a vector of `M`. An additive map `S ⊗[R] Û → M` which is locally constant
in `x ↦ s ⊗ x`, for each `s`, and sends `s ⊗ b`, for `b` in the enveloping algebra over `R`, to the
action of its image on `m`, is the orbit map of `m` for the action of `Û_S`. -/
theorem eq_limSmul_completedEnvelopingBaseChangeEquiv_of_isLocallyConstant {M : ModuleCat US}
    (hM : smoothModules (fun n : ℕ ↦ orderLeftIdeal ΦS hΦS hΦsS aS n) M) {m : M}
    {g : S ⊗[R] CompletedEnveloping Φ hΦ hΦs a →+ M}
    (hg : ∀ s, IsLocallyConstant fun x : CompletedEnveloping Φ hΦ hΦs a ↦ g (s ⊗ₜ x))
    (hgU : ∀ s b, g (s ⊗ₜ toCompletedEnveloping Φ hΦ hΦs a b) =
      envelopingBaseChangeHom S Φ hΦ hΦs a (s ⊗ₜ b) • m)
    (z : S ⊗[R] CompletedEnveloping Φ hΦ hΦs a) :
    g z = ModuleTower.limSmul hM (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a z) m := by
  rw [completedEnvelopingBaseChangeEquiv_apply]
  refine ModuleTower.eq_limSmul_limBaseChange_of_isLocallyConstant _ eU _ hM hg (fun s b ↦ ?_) z
  rw [envelopingBaseChangeEquiv_apply, ← hgU, coe_toCompletedEnveloping]

end TauCeti.CurrentAlgebra
