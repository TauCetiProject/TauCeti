/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.BaseChange
public import TauCeti.Algebra.Lie.Current.BaseChange.Enveloping
public import TauCeti.Algebra.Lie.Current.Completion
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Extension of scalars for the completed enveloping algebra

Let `Φ` be an invariant symmetric bilinear form on a Lie algebra `L` over a commutative ring `R`,
let `a ∈ R`, and let `Û = lim_n U / I_n` be the completed enveloping algebra of the residue central
extension of `Φ` at the central value `a` (`TauCeti.CurrentAlgebra.CompletedEnveloping`). Let `S`
be a commutative `R`-algebra, and let `Û_S` be the completed enveloping algebra of the extended form
`Φ_S` on `S ⊗[R] L` at the image of `a`. This file constructs the comparison homomorphism of
`S`-algebras

`S ⊗[R] Û → Û_S`

(`TauCeti.CurrentAlgebra.completedEnvelopingBaseChangeHom`) and shows that it is an isomorphism when
`S` is a finite projective `R`-module (`TauCeti.CurrentAlgebra.completedEnvelopingBaseChangeEquiv`).
For instance, if `R = k` is a field, `S` can be any finite-dimensional commutative `k`-algebra, such
as an Artinian local one, and the completed enveloping algebra with coefficients in `S` is
`S ⊗[k] Û`.

For every `S`, the comparison extends the comparison of enveloping algebras
(`TauCeti.CurrentAlgebra.envelopingBaseChangeHom`). It is the only homomorphism of `S`-algebras
which does so and is continuous on `Û`. On a smooth module `M` over the enveloping algebra over `S`,
the image of `s ⊗ x` acts as `x` followed by `s`. When `S` is a finite `R`-module, the comparison is
surjective, so this determines the action of `Û_S` on `M`, and when `S` is finitely presented
over `R`, it matches the kernels of the projections to `U / I_n`. None of this needs `S` to be
projective, so it applies to a surjection of Artinian local rings `R → S`.

Projectivity of `S` is used to exchange the tensor product with the inverse limit; see
`TauCeti.Algebra.Category.ModuleCat.Tower.BaseChange` for the comparison of completions along left
ideals.

## Main definitions

* `TauCeti.CurrentAlgebra.completedEnvelopingBaseChangeHom`: the comparison `S ⊗[R] Û →ₐ[S] Û_S`,
  for every commutative `R`-algebra `S`.
* `TauCeti.CurrentAlgebra.completedEnvelopingBaseChangeEquiv`: the isomorphism `S ⊗[R] Û ≃ₐ[S] Û_S`,
  for `S` finite projective over `R`.

## Main results

* `TauCeti.CurrentAlgebra.limπ_completedEnvelopingBaseChangeHom_tmul`: the coordinates of the
  comparison.
* `TauCeti.CurrentAlgebra.completedEnvelopingBaseChangeHom_surjective`: its surjectivity, for
  `S` finite over `R`.
* `TauCeti.CurrentAlgebra.eq_completedEnvelopingBaseChangeHom`: its uniqueness.
* `TauCeti.CurrentAlgebra.limSmul_completedEnvelopingBaseChangeHom_tmul`: its compatibility with
  the actions on smooth modules.
* `TauCeti.CurrentAlgebra.eq_limSmul_completedEnvelopingBaseChangeHom_of_isLocallyConstant`: the
  uniqueness of the action of `S ⊗[R] Û` on a smooth module.
* `TauCeti.CurrentAlgebra.completedEnvelopingBaseChangeHom_mem_completedOrderLeftIdeal_iff`: for `S`
  finitely presented over `R`, the comparison matches the kernels of the projections to `U / I_n`.
* `TauCeti.CurrentAlgebra.hasSum_completedEnvelopingBaseChangeHom_map`: a map `S → T` of
  `R`-algebras preserves convergence in the completed enveloping algebras over `S` and `T`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §2.1.2 and §3.2.1, for the completion
  `lim_N U / I_N` of the enveloping algebra of an affine Kac--Moody algebra at a fixed level.
-/

public section

noncomputable section

open TauCeti.UniversalEnvelopingAlgebra TensorProduct Topology
open LieAlgebra.ofTwoCocycle (centralElement envelopingι)

namespace TauCeti.CurrentAlgebra

variable {R L : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S] [LieRing L]
  [LieAlgebra R L] (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : R)

-- The extension `Φ_S` of the form to `S ⊗[R] L`, its invariance and its symmetry.
local notation "ΦS" => LinearMap.BilinForm.baseChange S Φ
local notation "hΦS" => LinearMap.BilinForm.lieInvariant.baseChange S hΦ
local notation "hΦsS" => LinearMap.BilinForm.isSymm_baseChange S hΦs
local notation "aS" => algebraMap R S a
-- The enveloping algebras at the central value `a` and the comparison between them.
local notation "UR" => CentralQuotient R (centralElement (twoCocycleOfBilinear R L Φ hΦ hΦs)) a
local notation "US" => CentralQuotient S
  (centralElement (twoCocycleOfBilinear S (S ⊗[R] L) ΦS hΦS hΦsS)) aS
local notation "fU" => envelopingBaseChangeHom S Φ hΦ hΦs a

/-! ### The comparison homomorphism -/

section Hom

/-- **Coefficient extension of the completed enveloping algebra**: the homomorphism of
`S`-algebras `S ⊗[R] Û → Û_S`, where `Û_S` is the completed enveloping algebra of the extension of
`Φ` to `S ⊗[R] L` at the image of `a`. It sends `s ⊗ x` to `s` times the image of `x` under the map
of completions induced by `U → U_S`. It is an isomorphism when `S` is a finite projective
`R`-module (`TauCeti.CurrentAlgebra.completedEnvelopingBaseChangeEquiv`). -/
def completedEnvelopingBaseChangeHom :
    S ⊗[R] CompletedEnveloping Φ hΦ hΦs a →ₐ[S] CompletedEnveloping ΦS hΦS hΦsS aS :=
  -- By definition, the unit of `Û` is the image of `1` and its multiplication is
  -- `ModuleTower.limMul`.
  Algebra.TensorProduct.algHomOfLinearMapTensorProduct
    (ModuleTower.limBaseChange (orderLeftIdeal_natCast_antitone ΦS hΦS hΦsS aS) fU
      (fun n ↦ map_envelopingBaseChangeHom_orderLeftIdeal_le S Φ hΦ hΦs a n))
    (ModuleTower.limBaseChange_tmul_limMul _ _ _
      (exists_forall_mul_mem_orderLeftIdeal_natCast Φ hΦ hΦs a)
      (exists_forall_mul_mem_orderLeftIdeal_natCast ΦS hΦS hΦsS aS))
    ((ModuleTower.limBaseChange_tmul_toLimQuotients _ _ _ 1 1).trans (congrArg _ (map_one fU)))

/-- The comparison of completions is the general comparison `TauCeti.ModuleTower.limBaseChange` of
completions along left ideals. -/
theorem completedEnvelopingBaseChangeHom_apply (z : S ⊗[R] CompletedEnveloping Φ hΦ hΦs a) :
    completedEnvelopingBaseChangeHom S Φ hΦ hΦs a z =
      ModuleTower.limBaseChange (orderLeftIdeal_natCast_antitone ΦS hΦS hΦsS aS) fU
        (fun n ↦ map_envelopingBaseChangeHom_orderLeftIdeal_le S Φ hΦ hΦs a n) z :=
  Algebra.TensorProduct.algHomOfLinearMapTensorProduct_apply _ _ _ z

/-- The comparison of completions extends the comparison of enveloping algebras, along the
canonical maps `U → Û`. -/
@[simp]
theorem completedEnvelopingBaseChangeHom_tmul_toLimQuotients (s : S) (b : UR) :
    completedEnvelopingBaseChangeHom S Φ hΦ hΦs a
        (s ⊗ₜ ModuleTower.toLimQuotients _ (orderLeftIdeal_natCast_antitone Φ hΦ hΦs a) b) =
      ModuleTower.toLimQuotients _ (orderLeftIdeal_natCast_antitone ΦS hΦS hΦsS aS)
        (envelopingBaseChangeHom S Φ hΦ hΦs a (s ⊗ₜ b)) := by
  rw [completedEnvelopingBaseChangeHom_apply, ModuleTower.limBaseChange_tmul_toLimQuotients]

/-- The comparison of completions on the generators given by extended currents. -/
theorem completedEnvelopingBaseChangeHom_baseChange_envelopingι
    (z : S ⊗[R] currentAlgebra R L) :
    completedEnvelopingBaseChangeHom S Φ hΦ hΦs a
        (((toCompletedEnveloping Φ hΦ hΦs a).toLinearMap ∘ₗ
          envelopingι (twoCocycleOfBilinear R L Φ hΦ hΦs) a).baseChange S z) =
      toCompletedEnveloping ΦS hΦS hΦsS aS
        (envelopingι (twoCocycleOfBilinear S (S ⊗[R] L) ΦS hΦS hΦsS) aS
          (baseChangeHom R S L z)) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul s u => simp [coe_toCompletedEnveloping]

/-- Coefficient extension of the generators given by currents is natural in the coefficients. -/
theorem map_baseChange_envelopingι {T : Type*} [CommRing T] [Algebra R T] (φ : S →ₐ[R] T)
    (z : S ⊗[R] currentAlgebra R L) :
    Algebra.TensorProduct.map φ (.id R (CompletedEnveloping Φ hΦ hΦs a))
        (((toCompletedEnveloping Φ hΦ hΦs a).toLinearMap ∘ₗ
          envelopingι (twoCocycleOfBilinear R L Φ hΦ hΦs) a).baseChange S z) =
      ((toCompletedEnveloping Φ hΦ hΦs a).toLinearMap ∘ₗ
        envelopingι (twoCocycleOfBilinear R L Φ hΦ hΦs) a).baseChange T
          (φ.toLinearMap.rTensor _ z) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul s u => simp

/-- The comparison of completions is continuous on `Û`. -/
theorem continuous_completedEnvelopingBaseChangeHom_tmul (s : S) :
    Continuous fun x : CompletedEnveloping Φ hΦ hΦs a ↦
      completedEnvelopingBaseChangeHom S Φ hΦ hΦs a (s ⊗ₜ x) := by
  simp only [completedEnvelopingBaseChangeHom_apply]
  exact ModuleTower.continuous_limBaseChange_tmul _ _ _ s

/-- The comparison of completions is surjective, for every finite `R`-module `S`. -/
theorem completedEnvelopingBaseChangeHom_surjective [Module.Finite R S] :
    Function.Surjective (completedEnvelopingBaseChangeHom S Φ hΦ hΦs a) := by
  rw [funext (completedEnvelopingBaseChangeHom_apply S Φ hΦ hΦs a)]
  exact ModuleTower.limBaseChange_surjective _ _ _ (envelopingBaseChangeHom_surjective S Φ hΦ hΦs a)
    fun n ↦ (orderLeftIdeal_baseChange S Φ hΦ hΦs a n).le

variable {S Φ hΦ hΦs a}

/-- **The coordinates of the comparison of completions**: if `b` represents the `n`-th coordinate of
`x`, then the image of `s ⊗ b` represents that of the image of `s ⊗ x`. -/
theorem limπ_completedEnvelopingBaseChangeHom_tmul (s : S)
    {x : CompletedEnveloping Φ hΦ hΦs a} {n : ℕ} {b : UR}
    (hb : ModuleTower.quotientsπ _ (orderLeftIdeal_natCast_antitone Φ hΦ hΦs a) n b =
      (orderQuotientTower Φ hΦ hΦs a).limπ n x) :
    (orderQuotientTower ΦS hΦS hΦsS aS).limπ n
        (completedEnvelopingBaseChangeHom S Φ hΦ hΦs a (s ⊗ₜ x)) =
      ModuleTower.quotientsπ _ (orderLeftIdeal_natCast_antitone ΦS hΦS hΦsS aS) n
        (envelopingBaseChangeHom S Φ hΦ hΦs a (s ⊗ₜ b)) := by
  rw [completedEnvelopingBaseChangeHom_apply]
  exact ModuleTower.limπ_limBaseChange_tmul _ _ _ s hb

/-- **Uniqueness of the comparison of completions.** A homomorphism of `S`-algebras `S ⊗[R] Û → Û_S`
which is continuous on `Û` and extends the comparison of enveloping algebras is
`TauCeti.CurrentAlgebra.completedEnvelopingBaseChangeHom`. -/
theorem eq_completedEnvelopingBaseChangeHom
    {g : S ⊗[R] CompletedEnveloping Φ hΦ hΦs a →ₐ[S] CompletedEnveloping ΦS hΦS hΦsS aS}
    (hg : Continuous fun x : CompletedEnveloping Φ hΦ hΦs a ↦ g (1 ⊗ₜ x))
    (h : ∀ b : UR, g (1 ⊗ₜ toCompletedEnveloping Φ hΦ hΦs a b) =
      toCompletedEnveloping ΦS hΦS hΦsS aS (envelopingBaseChangeHom S Φ hΦ hΦs a (1 ⊗ₜ b))) :
    g = completedEnvelopingBaseChangeHom S Φ hΦ hΦs a := by
  refine AlgHom.ext fun z ↦ ?_
  rw [completedEnvelopingBaseChangeHom_apply, ← AlgHom.toLinearMap_apply]
  refine LinearMap.congr_fun (ModuleTower.eq_limBaseChange (g := g.toLinearMap)
    (hJ := orderLeftIdeal_natCast_antitone Φ hΦ hΦs a) _ fU _ hg fun b ↦ ?_) z
  rw [AlgHom.toLinearMap_apply, ← coe_toCompletedEnveloping, h, coe_toCompletedEnveloping]

/-- **The comparison is compatible with the actions on smooth modules.** Let `M` be a smooth module
over the enveloping algebra over `S`. The image of `s ⊗ x` acts on `M` as `x` followed by `s`, where
`x` acts on `M` as a smooth module over the enveloping algebra over `R`. -/
theorem limSmul_completedEnvelopingBaseChangeHom_tmul {M : ModuleCat US}
    (hM : smoothModules (fun n : ℕ ↦ orderLeftIdeal ΦS hΦS hΦsS aS n) M)
    (s : S) (x : CompletedEnveloping Φ hΦ hΦs a) (m : M) :
    ModuleTower.limSmul hM (completedEnvelopingBaseChangeHom S Φ hΦ hΦs a (s ⊗ₜ x)) m =
      algebraMap S US s • (ModuleTower.limSmul
        (M := (ModuleCat.restrictScalars (AlgHom.baseChangeRingHom fU)).obj M)
        (ModuleTower.smoothModules_restrictScalars_baseChangeRingHom fU
          (fun n ↦ map_envelopingBaseChangeHom_orderLeftIdeal_le S Φ hΦ hΦs a n) hM) x m : M) := by
  rw [completedEnvelopingBaseChangeHom_apply]
  exact ModuleTower.limSmul_limBaseChange_tmul _ _ _ hM s x m

/-- **Uniqueness of the action on a smooth module.** Let `M` be a smooth module over the enveloping
algebra over `S`, and `m` a vector of `M`. An additive map `S ⊗[R] Û → M` which is locally constant
in `x ↦ s ⊗ x`, for each `s`, and sends `s ⊗ b`, for `b` in the enveloping algebra over `R`, to the
action of its image on `m`, is the orbit map of `m` for the action of `Û_S`. -/
theorem eq_limSmul_completedEnvelopingBaseChangeHom_of_isLocallyConstant {M : ModuleCat US}
    (hM : smoothModules (fun n : ℕ ↦ orderLeftIdeal ΦS hΦS hΦsS aS n) M) {m : M}
    {g : S ⊗[R] CompletedEnveloping Φ hΦ hΦs a →+ M}
    (hg : ∀ s, IsLocallyConstant fun x : CompletedEnveloping Φ hΦ hΦs a ↦ g (s ⊗ₜ x))
    (hgU : ∀ s b, g (s ⊗ₜ toCompletedEnveloping Φ hΦ hΦs a b) =
      envelopingBaseChangeHom S Φ hΦ hΦs a (s ⊗ₜ b) • m)
    (z : S ⊗[R] CompletedEnveloping Φ hΦ hΦs a) :
    g z = ModuleTower.limSmul hM (completedEnvelopingBaseChangeHom S Φ hΦ hΦs a z) m := by
  rw [completedEnvelopingBaseChangeHom_apply]
  refine ModuleTower.eq_limSmul_limBaseChange_of_isLocallyConstant _ fU _ hM hg (fun s b ↦ ?_) z
  rw [← hgU, coe_toCompletedEnveloping]

end Hom

variable {S Φ hΦ hΦs a} in
/-- **The comparison of completions matches the left ideals**: if `S` is a finitely presented
`R`-module, the image of `z` lies in the kernel of the projection to `U / I_n` over `S` exactly when
`z` lies in the extension of scalars of the kernel of the projection over `R`. -/
theorem completedEnvelopingBaseChangeHom_mem_completedOrderLeftIdeal_iff
    [Module.FinitePresentation R S] {n : ℕ}
    {z : S ⊗[R] CompletedEnveloping Φ hΦ hΦs a} :
    completedEnvelopingBaseChangeHom S Φ hΦ hΦs a z ∈
        completedOrderLeftIdeal ΦS hΦS hΦsS aS n ↔
      z ∈ ((completedOrderLeftIdeal Φ hΦ hΦs a n).restrictScalars R).baseChange S := by
  rw [mem_completedOrderLeftIdeal, completedEnvelopingBaseChangeHom_apply]
  -- The two kernels are the same `R`-submodule, seen as left ideals over `Û` and over `U`.
  have h : (completedOrderLeftIdeal Φ hΦ hΦs a n).restrictScalars R =
      (LinearMap.ker ((orderQuotientTower Φ hΦ hΦs a).limπ n)).restrictScalars R :=
    Submodule.ext fun x ↦ by
      rw [Submodule.restrictScalars_mem, Submodule.restrictScalars_mem,
        mem_completedOrderLeftIdeal, LinearMap.mem_ker]
  rw [h]
  exact ModuleTower.limπ_limBaseChange_eq_zero_iff
    (orderLeftIdeal_natCast_antitone ΦS hΦS hΦsS aS) fU
    (fun n ↦ map_envelopingBaseChangeHom_orderLeftIdeal_le S Φ hΦ hΦs a n)
    (envelopingBaseChangeHom_bijective S Φ hΦ hΦs a)
    (orderLeftIdeal_baseChange S Φ hΦ hΦs a n).le

variable {S Φ hΦ hΦs a} in
/-- One inclusion of the left ideals holds for every `S`: the comparison maps the extension of
scalars of the kernel of the projection to `U / I_n` over `R` to the kernel over `S`. -/
theorem completedEnvelopingBaseChangeHom_mem_completedOrderLeftIdeal {n : ℕ}
    {z : S ⊗[R] CompletedEnveloping Φ hΦ hΦs a}
    (hz : z ∈ ((completedOrderLeftIdeal Φ hΦ hΦs a n).restrictScalars R).baseChange S) :
    completedEnvelopingBaseChangeHom S Φ hΦ hΦs a z ∈
      completedOrderLeftIdeal ΦS hΦS hΦsS aS n := by
  refine (completedEnvelopingBaseChangeHom S Φ hΦ hΦs a).toLinearMap.map_mem_of_mem_baseChange
    (q := (completedOrderLeftIdeal ΦS hΦS hΦsS aS n).restrictScalars S) (fun x hx ↦ ?_) hz
  rw [Submodule.restrictScalars_mem, mem_completedOrderLeftIdeal] at hx
  rw [AlgHom.toLinearMap_apply, Submodule.restrictScalars_mem, mem_completedOrderLeftIdeal,
    limπ_completedEnvelopingBaseChangeHom_tmul 1 (b := 0) (by rw [hx, map_zero]), tmul_zero,
    map_zero, map_zero]

variable {S Φ hΦ hΦs a} in
/-- **Convergence is preserved by maps of coefficients**: let `φ : S → T` be a map of `R`-algebras,
with `S` finitely presented as an `R`-module. If the images of elements `z i` of `S ⊗[R] Û` in the
completed enveloping algebra over `S` have the sum given by `w`, then the images of the
`(φ ⊗ Û) (z i)` in the completed enveloping algebra over `T` have the sum given by
`(φ ⊗ Û) w`. -/
theorem hasSum_completedEnvelopingBaseChangeHom_map [Module.FinitePresentation R S] {T : Type*}
    [CommRing T] [Algebra R T] (φ : S →ₐ[R] T) {ι : Type*}
    {z : ι → S ⊗[R] CompletedEnveloping Φ hΦ hΦs a} {w : S ⊗[R] CompletedEnveloping Φ hΦ hΦs a}
    (h : HasSum (fun i ↦ completedEnvelopingBaseChangeHom S Φ hΦ hΦs a (z i))
      (completedEnvelopingBaseChangeHom S Φ hΦ hΦs a w)) :
    HasSum (fun i ↦ completedEnvelopingBaseChangeHom T Φ hΦ hΦs a
        (Algebra.TensorProduct.map φ (.id R (CompletedEnveloping Φ hΦ hΦs a)) (z i)))
      (completedEnvelopingBaseChangeHom T Φ hΦ hΦs a
        (Algebra.TensorProduct.map φ (.id R (CompletedEnveloping Φ hΦ hΦs a)) w)) := by
  -- Give `S ⊗[R] Û` the topology of the completed enveloping algebra over `S`.
  let : TopologicalSpace (S ⊗[R] CompletedEnveloping Φ hΦ hΦs a) :=
    .induced (completedEnvelopingBaseChangeHom S Φ hΦ hΦs a) inferInstance
  have hS : IsInducing (completedEnvelopingBaseChangeHom S Φ hΦ hΦs a) := .induced _
  have : IsTopologicalAddGroup (S ⊗[R] CompletedEnveloping Φ hΦ hΦs a) :=
    isTopologicalAddGroup_induced (completedEnvelopingBaseChangeHom S Φ hΦ hΦs a)
  let F := (completedEnvelopingBaseChangeHom T Φ hΦ hΦs a).toRingHom.comp
    (Algebra.TensorProduct.map φ (.id R (CompletedEnveloping Φ hΦ hΦs a))).toRingHom
  have hF : Continuous F := by
    refine continuous_of_continuousAt_zero F ?_
    rw [ContinuousAt, map_zero, hS.nhds_eq_comap, map_zero,
      ((hasBasis_nhds_zero_completedOrderLeftIdeal ΦS hΦS hΦsS aS).comap _).tendsto_iff
        (hasBasis_nhds_zero_completedOrderLeftIdeal _ _ _ _)]
    refine fun n _ ↦ ⟨n, trivial, fun x hx ↦
      completedEnvelopingBaseChangeHom_mem_completedOrderLeftIdeal ?_⟩
    rw [Set.mem_preimage, SetLike.mem_coe,
      completedEnvelopingBaseChangeHom_mem_completedOrderLeftIdeal_iff] at hx
    -- The map `φ ⊗ Û` is semilinear over `φ`.
    let f : S ⊗[R] CompletedEnveloping Φ hΦ hΦs a →ₛₗ[(φ : S →+* T)]
        T ⊗[R] CompletedEnveloping Φ hΦ hΦs a :=
      { φ.toLinearMap.rTensor (CompletedEnveloping Φ hΦ hΦs a) with
        map_smul' := AlgHom.rTensor_toLinearMap_apply_smul φ }
    have hf (y : S ⊗[R] CompletedEnveloping Φ hΦ hΦs a) :
        f y = Algebra.TensorProduct.map φ (.id R (CompletedEnveloping Φ hΦ hΦs a)) y :=
      AlgHom.rTensor_toLinearMap_apply _ φ y
    exact hf x ▸ f.map_mem_of_mem_baseChange (fun y hy ↦ by
      simpa [hf] using Submodule.tmul_mem_baseChange_of_mem (1 : T) hy) hx
  simpa [F, Function.comp_def] using ((hS.hasSum_iff _ _).1 h).map F hF

/-! ### The isomorphism -/

section Equiv

variable [Module.Finite R S] [Module.Projective R S]

/-- The comparison of completions is bijective when `S` is a finite projective `R`-module. -/
theorem completedEnvelopingBaseChangeHom_bijective :
    Function.Bijective (completedEnvelopingBaseChangeHom S Φ hΦ hΦs a) := by
  have := Module.finitePresentation_of_projective R S
  rw [funext (completedEnvelopingBaseChangeHom_apply S Φ hΦ hΦs a),
    ← ModuleTower.coe_limBaseChangeEquiv _ fU (fun n ↦ orderLeftIdeal_baseChange S Φ hΦ hΦs a n)
      (envelopingBaseChangeHom_bijective S Φ hΦ hΦs a)]
  exact LinearEquiv.bijective _

/-- **The completed enveloping algebra commutes with finite projective coefficient extension**:
the isomorphism of `S`-algebras `S ⊗[R] Û ≃ Û_S` given by
`TauCeti.CurrentAlgebra.completedEnvelopingBaseChangeHom`. -/
def completedEnvelopingBaseChangeEquiv :
    S ⊗[R] CompletedEnveloping Φ hΦ hΦs a ≃ₐ[S] CompletedEnveloping ΦS hΦS hΦsS aS :=
  .ofBijective (completedEnvelopingBaseChangeHom S Φ hΦ hΦs a)
    (completedEnvelopingBaseChangeHom_bijective S Φ hΦ hΦs a)

@[simp]
theorem completedEnvelopingBaseChangeEquiv_apply (z : S ⊗[R] CompletedEnveloping Φ hΦ hΦs a) :
    completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a z =
      completedEnvelopingBaseChangeHom S Φ hΦ hΦs a z :=
  (rfl)

@[simp]
theorem toAlgHom_completedEnvelopingBaseChangeEquiv :
    (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).toAlgHom =
      completedEnvelopingBaseChangeHom S Φ hΦ hΦs a :=
  AlgEquiv.toAlgHom_ofBijective _ _

@[simp]
theorem completedEnvelopingBaseChangeEquiv_symm_completedEnvelopingBaseChangeHom
    (z : S ⊗[R] CompletedEnveloping Φ hΦ hΦs a) :
    (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).symm
      (completedEnvelopingBaseChangeHom S Φ hΦ hΦs a z) = z :=
  (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).symm_apply_apply z

/-- The inverse comparison of completions extends the inverse comparison of enveloping algebras. -/
@[simp]
theorem completedEnvelopingBaseChangeEquiv_symm_toLimQuotients (s : S) (b : UR) :
    (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).symm
        (ModuleTower.toLimQuotients _ (orderLeftIdeal_natCast_antitone ΦS hΦS hΦsS aS)
          (envelopingBaseChangeHom S Φ hΦ hΦs a (s ⊗ₜ b))) =
      s ⊗ₜ ModuleTower.toLimQuotients _ (orderLeftIdeal_natCast_antitone Φ hΦ hΦs a) b := by
  rw [AlgEquiv.symm_apply_eq, completedEnvelopingBaseChangeEquiv_apply,
    completedEnvelopingBaseChangeHom_tmul_toLimQuotients]

end Equiv

end TauCeti.CurrentAlgebra
