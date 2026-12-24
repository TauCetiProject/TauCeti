/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.Topology.Defs.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Fixed
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Fixed
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Stabilizer
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Flat.FaithfullyFlat.LiftBaseChange

/-!
# Coordinates as evaluations of invariants

Let the linearly reductive group `G = Spec H` over a field `k` act on affine schemes `X` and `Y`,
and let `x` be a rational point of `X` with a closed orbit. If the stabilizer of `x` fixes a point
`y` of `Y`, then the value `m y` of a function `m` on `Y` is the value `t (y, x)` of a `G`-invariant
function `t` on `Y × X`. One `t` serves for all such points `y`.

The file proves this for comodules. The point `x` is a linear form `q` on a comodule `A`, and `y`
is a linear form on a comodule `M`. The orbit map of `x` is the map `a ↦ ∑ q a₍₀₎ • a₍₁₎` to `H`.
If the orbit is closed, then the image `B` of this map is the coordinate ring of the orbit, and `H`
is faithfully flat over `B`. The assumption here is that `B` is a subalgebra with this property.

## Main statements

* `TauCeti.Comodule.exists_mem_fixedSubcomodule_forall_apply_eq`: the statement above.
* `TauCeti.Comodule.continuous_apply_of_forall_mem_fixedSubcomodule`: if the invariant evaluations
  of a family of such points are continuous, then their coordinates are continuous.
* `TauCeti.Comodule.exists_mem_fixedSubcomodule_map_eq_of_forall_endOfPoint`: the same for one
  surjective linear map `π : M → N` that is fixed by the stabilizer of `q`: each element of `N` is
  the value of `π ⊗ q` at an invariant.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  Proposition 11.7, where coordinates of the reconstructed element are functions of invariants.
-/

public section

universe u v

open TensorProduct

namespace TauCeti

namespace Comodule

section Fixed

variable {k : Type u} {H : Type v} {W N : Type*} [Field k] [Semiring H] [Bialgebra k H]
  [AddCommMonoid W] [Module k W]
  [Comodule k H W] [AddCommMonoid N] [Module k N]

/-- Let `ℓ : W → N` be a linear map on a comodule over a linearly reductive Hopf algebra. If `n ⊗ 1`
is in the image of `w ↦ ∑ ℓ w₍₀₎ ⊗ w₍₁₎`, then `n` is the value of `ℓ` at an invariant vector. -/
theorem exists_mem_fixedSubcomodule_apply_eq (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H)
    (ℓ : W →ₗ[k] N) {n : N} (hn : ∃ w, ℓ.rTensor H (coact (R := k) (C := H) w) = n ⊗ₜ[k] 1) :
    ∃ w ∈ fixedSubcomodule k H W, ℓ w = n := by
  let _ := cofree (R := k) (C := H) (M := N)
  obtain ⟨w, hw, h⟩ := (Hom.cofreeLift (C := H) ℓ).exists_fixed_preimage_of_isLinearlyReductive hH
    (cofreeFixedEquiv k H N n).property (by simpa using hn)
  refine ⟨w, hw, ?_⟩
  rw [← Hom.cofreeCounit_comp_cofreeLift (C := H) ℓ, LinearMap.comp_apply]
  exact (congrArg (cofreeCounit k H N) h).trans (by simp)

end Fixed

section Evaluation

variable {k : Type u} {H : Type v} {A M N : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup A] [Module k A]
  [Comodule k H A] [AddCommGroup M] [Module k M] [Comodule k H M] [AddCommGroup N] [Module k N]

/-- The coaction of `m ⊗ a`, with `π` applied to `m₍₀₎` and `q` to `a₍₀₎`. -/
private theorem comm_rTensor_tensorCoact (π : M →ₗ[k] N) (q : A →ₗ[k] k) (m : M) (a : A) :
    TensorProduct.comm k N H
        (((TensorProduct.rid k N).toLinearMap ∘ₗ TensorProduct.map π q).rTensor H
          (tensorCoact (R := k) (C := H) (m ⊗ₜ[k] a))) =
      matrixCoefficient (R := k) (C := H) q a •
        TensorProduct.comm k N H (π.rTensor H (coact (R := k) (C := H) m)) := by
  rw [tensorCoact_tmul, matrixCoefficient_def]
  induction coact (R := k) (C := H) m with
  | add x y hx hy => simp only [add_tmul, map_add, smul_add, hx, hy]
  | tmul m c =>
    induction coact (R := k) (C := H) a with
    | add x y hx hy => simp only [tmul_add, map_add, add_smul, hx, hy]
    | tmul a d =>
      simp only [tensorCombine_tmul_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply, map_tmul,
        LinearEquiv.coe_toLinearMap, rid_tmul, comm_tmul, LinearMap.id_apply, lid_tmul, smul_tmul',
        smul_eq_mul, tmul_smul, smul_mul_assoc, mul_comm c d]

attribute [local instance] tensor

/-- **Invariants of a tensor product, evaluated at a point.** Let `q : A → k` be a linear form on a
comodule over a linearly reductive commutative Hopf algebra `H`. Let the coefficients `∑ q a₍₀₎ •
a₍₁₎` form a subalgebra `B` of `H` over which `H` is faithfully flat. Let `π : M → N` be a
surjective linear map on a comodule such that all `∑ π m₍₀₎ ⊗ m₍₁₎` lie in `N ⊗ B`. It is enough
that every element of `B` is such a coefficient. Then each
element of `N` is the value of `π ⊗ q` at an invariant element of `M ⊗ A`. -/
theorem exists_mem_fixedSubcomodule_map_eq (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H)
    (q : A →ₗ[k] k) {B : Subalgebra k H} [Module.FaithfullyFlat B H]
    (hB : B.toSubmodule ≤ LinearMap.range (matrixCoefficientLinear (R := k) (C := H) q))
    {π : M →ₗ[k] N} (hπ : Function.Surjective π)
    (hM : ∀ m, π.rTensor H (coact (R := k) (C := H) m) ∈
      LinearMap.range (B.toSubmodule.subtype.lTensor N)) (n : N) :
    ∃ t ∈ fixedSubcomodule k H (M ⊗[k] A), TensorProduct.rid k N (TensorProduct.map π q t) = n := by
  refine exists_mem_fixedSubcomodule_apply_eq hH
    ((TensorProduct.rid k N).toLinearMap ∘ₗ TensorProduct.map π q) ?_
  -- Write `∑ m₍₁₎ ⊗ π m₍₀₎` as the image of `s m` in `B ⊗ N`.
  have hinj : Function.Injective (B.val.toLinearMap.rTensor N) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hs (m : M) : ∃ y, B.val.toLinearMap.rTensor N y =
      TensorProduct.comm k N H (π.rTensor H (coact (R := k) (C := H) m)) := by
    obtain ⟨y, hy⟩ := hM m
    have hB' : B.toSubmodule.subtype = B.val.toLinearMap := B.toSubmodule_subtype
    exact ⟨TensorProduct.comm k N B y, by rw [LinearMap.rTensor_comm, ← hy, hB']⟩
  let f : M →ₗ[k] H ⊗[k] N := (TensorProduct.comm k N H).toLinearMap ∘ₗ
    π.rTensor H ∘ₗ coact (R := k) (C := H)
  let s : M →ₗ[k] B ⊗[k] N :=
    LinearMap.codRestrictOfInjective f (B.val.toLinearMap.rTensor N) hinj hs
  have hs' (m : M) : B.val.toLinearMap.rTensor N (s m) =
      TensorProduct.comm k N H (π.rTensor H (coact (R := k) (C := H) m)) :=
    (LinearMap.codRestrictOfInjective_comp_apply f _ hinj hs m).trans (by
      simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap])
  obtain ⟨u, hu⟩ := s.surjective_liftBaseChange_of_faithfullyFlat_rTensor (S := H) (by
    have hval : IsScalarTower.toAlgHom k B H = B.val := by
      ext x
      simp [IsScalarTower.toAlgHom_apply, Subalgebra.algebraMap_apply]
    have hc : B.val.toLinearMap.rTensor N ∘ₗ s = f :=
      LinearMap.codRestrictOfInjective_comp f _ hinj hs
    rw [hval, hc]
    exact surjective_liftBaseChange_coact (H := H) hπ) (1 ⊗ₜ n)
  -- Every element of `B ⊗ M` comes from `M ⊗ A`.
  have hz (u : B ⊗[k] M) : ∃ t : M ⊗[k] A, TensorProduct.comm k N H
      (((TensorProduct.rid k N).toLinearMap ∘ₗ TensorProduct.map π q).rTensor H
        (tensorCoact (R := k) (C := H) t)) =
      B.val.toLinearMap.rTensor N (LinearMap.liftBaseChange B s u) := by
    induction u with
    | add x y hx hy =>
      obtain ⟨t, ht⟩ := hx
      obtain ⟨t', ht'⟩ := hy
      exact ⟨t + t', by simp only [map_add, ht, ht']⟩
    | tmul b m =>
      obtain ⟨a, ha⟩ := hB b.property
      rw [matrixCoefficientLinear_apply] at ha
      exact ⟨m ⊗ₜ a, by rw [comm_rTensor_tensorCoact, ha, LinearMap.liftBaseChange_tmul,
        AlgHom.rTensor_toLinearMap_apply_smul B.val, hs', Subalgebra.coe_val]⟩
  obtain ⟨t, ht⟩ := hz u
  refine ⟨t, (TensorProduct.comm k N H).injective ?_⟩
  rw [tensor_coact, ht, hu]
  simp

/-- **Invariants of a tensor product, evaluated at a point with a closed orbit.** Let the
commutative Hopf algebra `H` be linearly reductive, and let `q : A → k` be a linear form on a
comodule such that the coefficients `∑ q a₍₀₎ • a₍₁₎` form a subalgebra `B` of `H` over which `H`
is faithfully flat. Let `π : M → N` be a surjective linear map on a comodule that is fixed by all
points of `H` that fix `q`. Then each element of `N` is the value of `π ⊗ q` at an invariant
element of `M ⊗ A`. -/
theorem exists_mem_fixedSubcomodule_map_eq_of_forall_endOfPoint
    (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H) (q : A →ₗ[k] k) {B : Subalgebra k H}
    [Module.FaithfullyFlat B H]
    (hB : B.toSubmodule = LinearMap.range (matrixCoefficientLinear (R := k) (C := H) q))
    {π : M →ₗ[k] N} (hπ : Function.Surjective π)
    (h : ∀ (T : Type v) [CommRing T] [Algebra k T] (c : H →ₐ[k] T),
      q.baseChange T ∘ₗ endOfPoint A c = q.baseChange T →
        π.baseChange T ∘ₗ endOfPoint M c = π.baseChange T) (n : N) :
    ∃ t ∈ fixedSubcomodule k H (M ⊗[k] A), TensorProduct.rid k N (TensorProduct.map π q t) = n :=
  exists_mem_fixedSubcomodule_map_eq hH q hB.le hπ
    (rTensor_coact_mem_range_of_forall_endOfPoint q hB.ge π h) n

/-- **A coordinate as an invariant evaluation.** Let the commutative Hopf algebra `H` be linearly
reductive, and let `q : A → k` be a linear form on a comodule such that the coefficients `∑ q a₍₀₎
• a₍₁₎` form a subalgebra `B` of `H` over which `H` is faithfully flat. Then for each `m` in a
comodule `M` there is one invariant `t` in `M ⊗ A` such that `ℓ m = (ℓ ⊗ q) t` for all linear forms
`ℓ` on `M` that are fixed by all points of `H` that fix `q`. -/
theorem exists_mem_fixedSubcomodule_forall_apply_eq
    (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H) (q : A →ₗ[k] k) {B : Subalgebra k H}
    [Module.FaithfullyFlat B H]
    (hB : B.toSubmodule = LinearMap.range (matrixCoefficientLinear (R := k) (C := H) q)) (m : M) :
    ∃ t ∈ fixedSubcomodule k H (M ⊗[k] A), ∀ ℓ : M →ₗ[k] k,
      (∀ (T : Type v) [CommRing T] [Algebra k T] (c : H →ₐ[k] T),
        q.baseChange T ∘ₗ endOfPoint A c = q.baseChange T →
          ℓ.baseChange T ∘ₗ endOfPoint M c = ℓ.baseChange T) →
      TensorProduct.rid k k (TensorProduct.map ℓ q t) = ℓ m := by
  -- `S` is the set of these linear forms, and `K` is the intersection of their kernels.
  let S : Set (M →ₗ[k] k) := {ℓ | ∀ (T : Type v) [CommRing T] [Algebra k T] (c : H →ₐ[k] T),
    q.baseChange T ∘ₗ endOfPoint A c = q.baseChange T →
      ℓ.baseChange T ∘ₗ endOfPoint M c = ℓ.baseChange T}
  let K : Submodule k M := ⨅ ℓ : S, LinearMap.ker ℓ.val
  have hK (ℓ : S) : K ≤ LinearMap.ker ℓ.val := iInf_le _ ℓ
  let e (ℓ : S) : M ⧸ K →ₗ[k] k := K.liftQ ℓ.val (hK ℓ)
  have he (ℓ : S) : e ℓ ∘ₗ K.mkQ = ℓ.val := K.liftQ_mkQ _ _
  have hsep (x : M ⧸ K) (h : ∀ ℓ, e ℓ x = 0) : x = 0 := by
    obtain ⟨x, rfl⟩ := K.mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero K).mpr ((Submodule.mem_iInf _).mpr fun ℓ ↦ by
      rw [LinearMap.mem_ker, ← he ℓ, LinearMap.comp_apply, h ℓ])
  -- The forms of `S` separate the points of `T ⊗ (M ⧸ K)`, so the same points fix `M → M ⧸ K`.
  have hfix (T : Type v) [CommRing T] [Algebra k T] (c : H →ₐ[k] T)
      (hc : q.baseChange T ∘ₗ endOfPoint A c = q.baseChange T) :
      K.mkQ.baseChange T ∘ₗ endOfPoint M c = K.mkQ.baseChange T := by
    refine LinearMap.ext fun z ↦ sub_eq_zero.mp ((TensorProduct.comm k T (M ⧸ K)).map_eq_zero_iff.mp
      (tensor_eq_zero_of_forall_rTensor_eq_zero e hsep _ fun ℓ ↦ ?_))
    have h₂ (y : T ⊗[k] M) : (e ℓ).baseChange T (K.mkQ.baseChange T y) = ℓ.val.baseChange T y := by
      rw [← he ℓ, LinearMap.baseChange_comp, LinearMap.comp_apply]
    have h₃ (y : T ⊗[k] (M ⧸ K)) : (e ℓ).rTensor T (TensorProduct.comm k T (M ⧸ K) y) =
        TensorProduct.comm k T k ((e ℓ).baseChange T y) := by
      rw [LinearMap.rTensor_comm, LinearMap.baseChange_eq_lTensor]
    rw [h₃, LinearMap.comp_apply, map_sub, h₂, h₂]
    simpa [sub_eq_zero] using LinearMap.congr_fun (ℓ.property T c hc) z
  obtain ⟨t, ht, h⟩ := exists_mem_fixedSubcomodule_map_eq_of_forall_endOfPoint hH q hB
    K.mkQ_surjective hfix (K.mkQ m)
  refine ⟨t, ht, fun ℓ hℓ ↦ ?_⟩
  have h₁ (t : M ⊗[k] A) : TensorProduct.rid k k (TensorProduct.map ℓ q t) =
      e ⟨ℓ, hℓ⟩ (TensorProduct.rid k _ (TensorProduct.map K.mkQ q t)) := by
    rw [← LinearMap.rid_rTensor_apply, LinearMap.rTensor_map, he]
  rw [h₁, h, ← LinearMap.comp_apply, he]

/-- **Continuity from invariant evaluations.** In `exists_mem_fixedSubcomodule_forall_apply_eq`,
let `ℓ w` be a family of linear forms on `M` over a topological space `W`, each fixed by all points
of `H` that fix `q`, and let `k` have a topology. If all invariant evaluations `w ↦ (ℓ w ⊗ q) t`
are continuous, then all coordinates `w ↦ ℓ w m` are continuous. -/
theorem continuous_apply_of_forall_mem_fixedSubcomodule [TopologicalSpace k] {W : Type*}
    [TopologicalSpace W] (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H) (q : A →ₗ[k] k)
    {B : Subalgebra k H} [Module.FaithfullyFlat B H]
    (hB : B.toSubmodule = LinearMap.range (matrixCoefficientLinear (R := k) (C := H) q))
    {ℓ : W → M →ₗ[k] k}
    (hℓ : ∀ (w : W) (T : Type v) [CommRing T] [Algebra k T] (c : H →ₐ[k] T),
      q.baseChange T ∘ₗ endOfPoint A c = q.baseChange T →
        (ℓ w).baseChange T ∘ₗ endOfPoint M c = (ℓ w).baseChange T)
    (h : ∀ t ∈ fixedSubcomodule k H (M ⊗[k] A),
      Continuous fun w ↦ TensorProduct.rid k k (TensorProduct.map (ℓ w) q t)) (m : M) :
    Continuous fun w ↦ ℓ w m := by
  obtain ⟨t, ht, hm⟩ := exists_mem_fixedSubcomodule_forall_apply_eq hH q hB m
  rw [show (fun w ↦ ℓ w m) = _ from funext fun w ↦ (hm (ℓ w) (hℓ w)).symm]
  exact h t ht

end Evaluation

end Comodule

end TauCeti
