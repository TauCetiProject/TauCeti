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
import TauCeti.Algebra.Coalgebra.Comodule.Evaluation
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Fixed
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RingTheory.Flat.FaithfullyFlat.LiftBaseChange
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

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
* `TauCeti.Comodule.rTensor_coact_mem_range_of_forall_endOfPoint`: if the stabilizer of `q` fixes
  `π`, then all `∑ π m₍₀₎ ⊗ m₍₁₎` lie in `N ⊗ B`.
* `TauCeti.Comodule.surjective_liftBaseChange_coact`: for a surjective `π`, the elements
  `∑ m₍₁₎ ⊗ π m₍₀₎` generate `H ⊗ N` over `H`.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  Proposition 11.7, where coordinates of the reconstructed element are functions of invariants.
-/

public section

universe u v

open TensorProduct WithConv

namespace TauCeti

namespace Comodule

section Span

variable {R H M N : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [AddCommGroup M] [Module R M]
  [Comodule R H M] [AddCommGroup N] [Module R N]

/-- For a surjective linear map `π : M → N` on a comodule over a Hopf algebra, the elements
`∑ m₍₁₎ ⊗ π m₍₀₎` span `H ⊗ N` over `H`. -/
theorem surjective_liftBaseChange_coact {π : M →ₗ[R] N} (hπ : Function.Surjective π) :
    Function.Surjective (LinearMap.liftBaseChange H ((TensorProduct.comm R N H).toLinearMap ∘ₗ
      π.rTensor H ∘ₗ coact (R := R) (C := H))) := by
  have h : LinearMap.liftBaseChange H ((TensorProduct.comm R N H).toLinearMap ∘ₗ
      π.rTensor H ∘ₗ coact (R := R) (C := H)) = π.baseChange H ∘ₗ endOfPoint M (.id R H) := by
    refine LinearMap.ext_one_tmul fun m ↦ ?_
    simp [endOfPoint_tmul, LinearMap.baseChange_eq_lTensor, LinearMap.lTensor_comm]
  rw [h]
  exact (LinearMap.lTensor_surjective H hπ).comp fun y ↦
    ⟨_, LinearMap.congr_fun (endOfPoint_comp_inv M (toConv (.id R H))) y⟩

/-- The points `g` and `g'` have the same effect after a linear map `ℓ` on a comodule if and only if
`ℓ` is fixed by `g g'⁻¹`. -/
theorem baseChange_comp_endOfPoint_mul_inv_eq_iff {T : Type*} [CommRing T] [Algebra R T]
    (ℓ : M →ₗ[R] N) (g g' : WithConv (H →ₐ[R] T)) :
    ℓ.baseChange T ∘ₗ endOfPoint M (g * g'⁻¹).ofConv = ℓ.baseChange T ↔
      ℓ.baseChange T ∘ₗ endOfPoint M g.ofConv = ℓ.baseChange T ∘ₗ endOfPoint M g'.ofConv := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · conv_rhs => rw [← h]
    rw [LinearMap.comp_assoc, ← endOfPoint_convMul, inv_mul_cancel_right]
  · rw [endOfPoint_convMul, ← LinearMap.comp_assoc, h, LinearMap.comp_assoc, endOfPoint_comp_inv,
      LinearMap.comp_id]

end Span

section Fixed

variable {k : Type u} {H : Type v} {W N : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup W] [Module k W]
  [Comodule k H W] [AddCommGroup N] [Module k N]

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
surjective linear map on a comodule such that all `∑ π m₍₀₎ ⊗ m₍₁₎` lie in `N ⊗ B`. Then each
element of `N` is the value of `π ⊗ q` at an invariant element of `M ⊗ A`. -/
theorem exists_mem_fixedSubcomodule_map_eq (hH : Coalgebra.IsLinearlyReductive.{u, v, u} k H)
    (q : A →ₗ[k] k) {B : Subalgebra k H} [Module.FaithfullyFlat B H]
    (hB : B.toSubmodule = LinearMap.range (matrixCoefficientLinear (R := k) (C := H) q))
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
    exact ⟨TensorProduct.comm k N B y, by rw [← hy]; exact LinearMap.rTensor_comm _ _⟩
  let s : M →ₗ[k] B ⊗[k] N := (LinearEquiv.ofInjective _ hinj).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict _ ((TensorProduct.comm k N H).toLinearMap ∘ₗ
      π.rTensor H ∘ₗ coact (R := k) (C := H)) hs
  have hs' (m : M) : B.val.toLinearMap.rTensor N (s m) =
      TensorProduct.comm k N H (π.rTensor H (coact (R := k) (C := H) m)) :=
    congrArg Subtype.val ((LinearEquiv.ofInjective _ hinj).apply_symm_apply _)
  obtain ⟨u, hu⟩ := surjective_liftBaseChange_of_faithfullyFlat (S := H) s (by
    convert surjective_liftBaseChange_coact (H := H) hπ using 2
    exact congrArg _ (LinearMap.ext hs')) (1 ⊗ₜ n)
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
      obtain ⟨a, ha⟩ := hB.le b.property
      rw [matrixCoefficientLinear_apply] at ha
      exact ⟨m ⊗ₜ a, by rw [comm_rTensor_tensorCoact, ha, LinearMap.liftBaseChange_tmul,
        AlgHom.rTensor_toLinearMap_apply_smul B.val, hs', Subalgebra.coe_val]⟩
  obtain ⟨t, ht⟩ := hz u
  refine ⟨t, (TensorProduct.comm k N H).injective ?_⟩
  rw [tensor_coact, ht, hu]
  simp

/-- The condition of `exists_mem_fixedSubcomodule_map_eq` holds if the points that fix `q` also fix
`π`. -/
theorem rTensor_coact_mem_range_of_forall_endOfPoint {H : Type v} [CommRing H] [HopfAlgebra k H]
    [Comodule k H A] [Comodule k H M] (q : A →ₗ[k] k) {B : Subalgebra k H}
    [Module.FaithfullyFlat B H]
    (hB : B.toSubmodule = LinearMap.range (matrixCoefficientLinear (R := k) (C := H) q))
    (π : M →ₗ[k] N)
    (h : ∀ (T : Type v) [CommRing T] [Algebra k T] (c : H →ₐ[k] T),
      q.baseChange T ∘ₗ endOfPoint A c = q.baseChange T →
        π.baseChange T ∘ₗ endOfPoint M c = π.baseChange T) (m : M) :
    π.rTensor H (coact (R := k) (C := H) m) ∈
      LinearMap.range (B.toSubmodule.subtype.lTensor N) := by
  let T := H ⊗[B] H
  let g₁ : H →ₐ[k] T := Algebra.TensorProduct.includeLeft
  let g₂ : H →ₐ[k] T := (Algebra.TensorProduct.includeRight : H →ₐ[B] T).restrictScalars k
  -- The points `g₁` and `g₂` agree on `B`, so `g₁ g₂⁻¹` fixes `q`.
  have hq : q.baseChange T ∘ₗ endOfPoint A g₁ = q.baseChange T ∘ₗ endOfPoint A g₂ := by
    refine LinearMap.ext_one_tmul fun a ↦ (AlgebraTensorModule.rid k T T).injective ?_
    have hb : matrixCoefficient (R := k) (C := H) q a ∈ B := by
      rw [← Subalgebra.mem_toSubmodule, hB]
      exact ⟨a, by simp⟩
    have h₂ : g₁ (matrixCoefficient (R := k) (C := H) q a) =
        g₂ (matrixCoefficient (R := k) (C := H) q a) :=
      Algebra.TensorProduct.tmul_one_eq_one_tmul (⟨_, hb⟩ : B)
    -- `Module.Dual.baseChange` is by definition the base change followed by this unitor.
    change Module.Dual.baseChange T q (endOfPoint A g₁ (1 ⊗ₜ a)) =
      Module.Dual.baseChange T q (endOfPoint A g₂ (1 ⊗ₜ a))
    rw [baseChange_endOfPoint_one_tmul, baseChange_endOfPoint_one_tmul, h₂]
  have hπ : π.baseChange T ∘ₗ endOfPoint M g₁ = π.baseChange T ∘ₗ endOfPoint M g₂ :=
    (baseChange_comp_endOfPoint_mul_inv_eq_iff π (toConv g₁) (toConv g₂)).mp
      (h T _ ((baseChange_comp_endOfPoint_mul_inv_eq_iff q (toConv g₁) (toConv g₂)).mpr hq))
  -- So the two images of `∑ π m₍₀₎ ⊗ m₍₁₎` in `N ⊗ (H ⊗[B] H)` are equal, and descent applies.
  have hex : Function.Exact (B.toSubmodule.subtype.lTensor N)
      (((Algebra.TensorProduct.includeLeftSubRight B H).restrictScalars k).lTensor N) :=
    Module.Flat.lTensor_exact N fun x ↦ Algebra.IsEffective.of_faithfullyFlat B H x
  refine (hex _).mp ?_
  have hd : (Algebra.TensorProduct.includeLeftSubRight B H).restrictScalars k =
      g₁.toLinearMap - g₂.toLinearMap := by
    ext x
    simp [T, g₁, g₂]
  rw [hd, LinearMap.lTensor_sub, LinearMap.sub_apply, sub_eq_zero]
  apply (TensorProduct.comm k N T).injective
  rw [← pointCochain_apply, ← pointCochain_apply, pointCochain_rTensor, pointCochain_rTensor,
    ← endOfPoint_one_tmul, ← endOfPoint_one_tmul]
  exact LinearMap.congr_fun hπ (1 ⊗ₜ m)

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
  exists_mem_fixedSubcomodule_map_eq hH q hB hπ
    (rTensor_coact_mem_range_of_forall_endOfPoint q hB π h) n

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
    exact (Submodule.Quotient.mk_eq_zero K).mpr ((Submodule.mem_iInf _).mpr h)
  -- The forms of `S` separate the points of `T ⊗ (M ⧸ K)`, so the same points fix `M → M ⧸ K`.
  have hfix (T : Type v) [CommRing T] [Algebra k T] (c : H →ₐ[k] T)
      (hc : q.baseChange T ∘ₗ endOfPoint A c = q.baseChange T) :
      K.mkQ.baseChange T ∘ₗ endOfPoint M c = K.mkQ.baseChange T := by
    refine LinearMap.ext fun z ↦ sub_eq_zero.mp ((TensorProduct.comm k T (M ⧸ K)).map_eq_zero_iff.mp
      (tensor_eq_zero_of_forall_rTensor_eq_zero e hsep _ fun ℓ ↦ ?_))
    have h₂ (y : T ⊗[k] M) : (e ℓ).baseChange T (K.mkQ.baseChange T y) = ℓ.val.baseChange T y := by
      rw [← he ℓ, LinearMap.baseChange_comp, LinearMap.comp_apply]
    have h₃ (y : T ⊗[k] (M ⧸ K)) : (e ℓ).rTensor T (TensorProduct.comm k T (M ⧸ K) y) =
        TensorProduct.comm k T k ((e ℓ).baseChange T y) :=
      LinearMap.rTensor_comm _ _
    rw [h₃, LinearMap.comp_apply, map_sub, h₂, h₂]
    simpa [sub_eq_zero] using LinearMap.congr_fun (ℓ.property T c hc) z
  obtain ⟨t, ht, h⟩ := exists_mem_fixedSubcomodule_map_eq_of_forall_endOfPoint hH q hB
    K.mkQ_surjective hfix (K.mkQ m)
  refine ⟨t, ht, fun ℓ hℓ ↦ ?_⟩
  have h₁ (t : M ⊗[k] A) : TensorProduct.rid k k (TensorProduct.map ℓ q t) =
      e ⟨ℓ, hℓ⟩ (TensorProduct.rid k _ (TensorProduct.map K.mkQ q t)) := by
    rw [← LinearMap.rid_rTensor_apply, LinearMap.rTensor_map, he]
  rw [h₁, h]
  exact LinearMap.congr_fun (he ⟨ℓ, hℓ⟩) m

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
