/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.PiTensorProduct.Dual
import TauCeti.LinearAlgebra.Unimodular

/-!
# Exterior flag spaces

`TauCeti.exteriorPower.FlagSpace R M d` is `⨂[R] i : Fin (d + 1), ⋀[R]^(i : ℕ) M`, hosting the
Plücker--Segre embedding of `d`-step flags in `M`. Every `v : Fin d → M` defines
`exteriorFlagVector R d v`, and linear maps act factorwise via `exteriorFlagMap d f`.

## Main definitions

* `TauCeti.exteriorPower.FlagSpace`: `⨂[R] i : Fin (d + 1), ⋀[R]^(i : ℕ) M`.
* `TauCeti.exteriorPower.flagSpaceSuccEquiv`:
  `FlagSpace R M (r + 1) ≃ₗ[R] FlagSpace R M r ⊗[R] ⋀[R]^(r + 1) M`.
* `TauCeti.exteriorPower.exteriorFlagVector`: flag tensor of prefix exterior products.
* `TauCeti.exteriorPower.exteriorFlagMap`: functorial action on `FlagSpace`.

## Main results

* `TauCeti.exteriorPower.flagSpaceSuccEquiv_tprod`,
  `TauCeti.exteriorPower.flagSpaceSuccEquiv_symm_tprod_tmul`: pure-tensor evaluation lemmas for
  `flagSpaceSuccEquiv`.
* `TauCeti.exteriorPower.exteriorFlagVector_def`, `TauCeti.exteriorPower.exteriorFlagMap_tprod`:
  indexed-tensor characterization of `exteriorFlagVector` and `exteriorFlagMap`.
* `TauCeti.exteriorPower.exteriorFlagMap_id`, `TauCeti.exteriorPower.exteriorFlagMap_comp`,
  `TauCeti.exteriorPower.exteriorFlagMap_exteriorFlagVector`: functoriality of `exteriorFlagMap`.
* `TauCeti.exteriorPower.exteriorFlagVector_ne_zero_iff`: `exteriorFlagVector k d v ≠ 0` iff
  `LinearIndependent k v`.
* `TauCeti.exteriorPower.span_singleton_exteriorFlagVector_eq_iff`: two linearly independent
  tuples generate the same flag line iff their prefix spans agree.
* `TauCeti.exteriorPower.exteriorFlagVector_mem_span_singleton_iff`: membership of one
  independent flag vector in the line of another iff each vector lies in the corresponding prefix
  span.

## References

* W. Fulton, *Young Tableaux*, LMSST 35, Cambridge University Press (1997), §9.1.
-/

public section

open scoped TensorProduct

namespace TauCeti.exteriorPower

universe u v w

variable (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]

/-- The indexed exterior-power tensor space `⨂[R] i : Fin (d + 1), ⋀[R]^(i : ℕ) M` hosting the
Plücker--Segre embedding of `d`-step flags in `M`. -/
abbrev FlagSpace (d : ℕ) : Type (max u v) :=
  ⨂[R] i : Fin (d + 1), ⋀[R]^(i : ℕ) M

/-- Canonical linear equivalence
`FlagSpace R M (r + 1) ≃ₗ[R] FlagSpace R M r ⊗[R] ⋀[R]^(r + 1) M`. -/
noncomputable def flagSpaceSuccEquiv (r : ℕ) :
    FlagSpace R M (r + 1) ≃ₗ[R] FlagSpace R M r ⊗[R] ⋀[R]^(r + 1) M :=
  (PiTensorProduct.reindex R (fun i : Fin (r + 1 + 1) ↦ ⋀[R]^(i : ℕ) M)
      finSumFinEquiv.symm).trans
    ((PiTensorProduct.tmulEquivDep R
        (fun j : Fin (r + 1) ⊕ Fin 1 ↦ ⋀[R]^(finSumFinEquiv j : ℕ) M)).symm.trans
      (TensorProduct.congr
        (PiTensorProduct.congr fun _ : Fin (r + 1) ↦ LinearEquiv.ofEq _ _ rfl)
        ((PiTensorProduct.subsingletonEquiv (0 : Fin 1)).trans (LinearEquiv.ofEq _ _ rfl))))

variable {M}

/-- `flagSpaceSuccEquiv` splits a pure tensor into its prefix tensor and its last factor. -/
@[simp]
theorem flagSpaceSuccEquiv_tprod (r : ℕ) (x : ∀ i : Fin (r + 2), ⋀[R]^(i : ℕ) M) :
    flagSpaceSuccEquiv R M r (PiTensorProduct.tprod R x) =
      (PiTensorProduct.tprod R fun j : Fin (r + 1) ↦ x j.castSucc) ⊗ₜ[R] x (Fin.last (r + 1)) := by
  dsimp only [flagSpaceSuccEquiv, LinearEquiv.trans_apply]
  simp only [PiTensorProduct.reindex_tprod, Equiv.symm_symm,
    PiTensorProduct.tmulEquivDep_symm_apply, TensorProduct.congr_tmul, PiTensorProduct.congr_tprod,
    LinearEquiv.trans_apply, PiTensorProduct.subsingletonEquiv_apply_tprod]
  rfl

/-- `(flagSpaceSuccEquiv R M r).symm` recombines a pure prefix tensor and a top factor into a
single pure tensor via `Fin.lastCases`. -/
@[simp]
theorem flagSpaceSuccEquiv_symm_tprod_tmul (r : ℕ)
    (y : ∀ j : Fin (r + 1), ⋀[R]^(j : ℕ) M) (z : ⋀[R]^(r + 1) M) :
    (flagSpaceSuccEquiv R M r).symm ((PiTensorProduct.tprod R y) ⊗ₜ[R] z) =
      PiTensorProduct.tprod R (Fin.lastCases z y) :=
  (flagSpaceSuccEquiv R M r).injective (by simp)

/-- The exterior flag vector `1 ⊗ v₀ ⊗ (v₀ ∧ v₁) ⊗ ⋯ ⊗ (v₀ ∧ ⋯ ∧ v_{d-1})`
associated to `v : Fin d → M`. -/
noncomputable def exteriorFlagVector (d : ℕ) (v : Fin d → M) : FlagSpace R M d :=
  PiTensorProduct.tprod R fun i : Fin (d + 1) ↦
    _root_.exteriorPower.ιMulti R i (v ∘ Fin.castLE (Nat.le_of_lt_succ i.isLt))

variable {R}

/-- `exteriorFlagVector R d v` is the pure tensor of prefix exterior products
`ιMulti R i (v ∘ Fin.castLE _)`. -/
theorem exteriorFlagVector_def (d : ℕ) (v : Fin d → M) :
    exteriorFlagVector R d v =
      PiTensorProduct.tprod R fun i : Fin (d + 1) ↦
        _root_.exteriorPower.ιMulti R i (v ∘ Fin.castLE (Nat.le_of_lt_succ i.isLt)) := by
  rfl

/-- Image of `exteriorFlagVector R (r + 1) v` under `flagSpaceSuccEquiv`. -/
@[simp]
theorem flagSpaceSuccEquiv_exteriorFlagVector (r : ℕ) (v : Fin (r + 1) → M) :
    flagSpaceSuccEquiv R M r (exteriorFlagVector R (r + 1) v) =
      exteriorFlagVector R r (v ∘ Fin.castSucc) ⊗ₜ[R]
        _root_.exteriorPower.ιMulti R (r + 1) v := by
  rw [exteriorFlagVector, flagSpaceSuccEquiv_tprod]
  rfl

/-- Base-case unfolding of `exteriorFlagVector` in degree `0`. -/
theorem exteriorFlagVector_zero (v : Fin 0 → M) :
    exteriorFlagVector R 0 v =
      (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).symm (_root_.exteriorPower.ιMulti R 0 v) :=
  (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).eq_symm_apply.mpr
    (by simp [exteriorFlagVector_def])

/-- Recursive unfolding of `exteriorFlagVector` in degree `r + 1`. -/
theorem exteriorFlagVector_succ (r : ℕ) (v : Fin (r + 1) → M) :
    exteriorFlagVector R (r + 1) v =
      (flagSpaceSuccEquiv R M r).symm
        (exteriorFlagVector R r (v ∘ Fin.castSucc) ⊗ₜ[R]
          _root_.exteriorPower.ιMulti R (r + 1) v) :=
  (flagSpaceSuccEquiv R M r).eq_symm_apply.mpr (flagSpaceSuccEquiv_exteriorFlagVector r v)

variable {N : Type w} [AddCommGroup N] [Module R N]

/-- Functorial action of an `R`-linear map `M →ₗ[R] N` on `FlagSpace`. -/
noncomputable def exteriorFlagMap (d : ℕ) (f : M →ₗ[R] N) :
    FlagSpace R M d →ₗ[R] FlagSpace R N d :=
  PiTensorProduct.map fun i : Fin (d + 1) ↦ _root_.exteriorPower.map i f

/-- `exteriorFlagMap d f` acts factorwise on pure tensors in `FlagSpace R M d`. -/
@[simp]
theorem exteriorFlagMap_tprod (d : ℕ) (f : M →ₗ[R] N)
    (x : ∀ i : Fin (d + 1), ⋀[R]^(i : ℕ) M) :
    exteriorFlagMap d f (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod R fun i : Fin (d + 1) ↦ _root_.exteriorPower.map i f (x i) := by
  simp [exteriorFlagMap]

/-- Evaluation of `exteriorFlagMap (r + 1) f` under `flagSpaceSuccEquiv`. -/
@[simp]
theorem flagSpaceSuccEquiv_exteriorFlagMap_apply (r : ℕ) (f : M →ₗ[R] N)
    (w : FlagSpace R M (r + 1)) :
    flagSpaceSuccEquiv R N r (exteriorFlagMap (r + 1) f w) =
      TensorProduct.map (exteriorFlagMap r f) (_root_.exteriorPower.map (r + 1) f)
        (flagSpaceSuccEquiv R M r w) := by
  induction w using PiTensorProduct.induction_on with
  | smul_tprod r' x => simp
  | add x y hx hy => simp [hx, hy]

/-- Base-case unfolding of `exteriorFlagMap` in degree `0`. -/
theorem exteriorFlagMap_zero (f : M →ₗ[R] N) :
    exteriorFlagMap 0 f =
      (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).symm.toLinearMap ∘ₗ
        _root_.exteriorPower.map 0 f ∘ₗ
          (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).toLinearMap := by
  refine LinearMap.ext fun w ↦ (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).injective ?_
  induction w using PiTensorProduct.induction_on with
  | smul_tprod r x => simp
  | add x y hx hy => simp [hx, hy]

/-- Recursive unfolding of `exteriorFlagMap` in degree `r + 1`. -/
theorem exteriorFlagMap_succ (r : ℕ) (f : M →ₗ[R] N) :
    exteriorFlagMap (r + 1) f =
      (flagSpaceSuccEquiv R N r).symm.toLinearMap ∘ₗ
        TensorProduct.map (exteriorFlagMap r f) (_root_.exteriorPower.map (r + 1) f) ∘ₗ
          (flagSpaceSuccEquiv R M r).toLinearMap :=
  LinearMap.ext fun w ↦ (flagSpaceSuccEquiv R N r).injective (by simp)

/-- `exteriorFlagMap d` sends the identity linear map to the identity. -/
@[simp]
theorem exteriorFlagMap_id (d : ℕ) :
    exteriorFlagMap d (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  simp [exteriorFlagMap]

/-- `exteriorFlagMap d` preserves composition of linear maps. -/
theorem exteriorFlagMap_comp {P : Type*} [AddCommGroup P] [Module R P] (d : ℕ)
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    exteriorFlagMap d (g ∘ₗ f) = exteriorFlagMap d g ∘ₗ exteriorFlagMap d f := by
  unfold exteriorFlagMap
  simp only [_root_.exteriorPower.map_comp, PiTensorProduct.map_comp]

/-- `exteriorFlagMap` carries the flag vector of `v` to the flag vector of `f ∘ v`. -/
@[simp]
theorem exteriorFlagMap_exteriorFlagVector (d : ℕ) (f : M →ₗ[R] N) (v : Fin d → M) :
    exteriorFlagMap d f (exteriorFlagVector R d v) = exteriorFlagVector R d (f ∘ v) := by
  simp [exteriorFlagMap, exteriorFlagVector, Function.comp_assoc]

/-- Over a field, `exteriorFlagVector k d v` is nonzero if and only if `v` is linearly
independent. -/
@[simp]
theorem exteriorFlagVector_ne_zero_iff {k : Type u} {V : Type v} [Field k]
    [AddCommGroup V] [Module k V] {d : ℕ} {v : Fin d → V} :
    exteriorFlagVector k d v ≠ 0 ↔ LinearIndependent k v := by
  rw [exteriorFlagVector_def, ne_eq, PiTensorProduct.tprod_eq_zero_iff, not_exists]
  refine ⟨fun h ↦ ?_, fun hv i ↦ ?_⟩
  · exact (_root_.exteriorPower.ιMulti_ne_zero_iff v).mp (h (Fin.last d))
  · exact (_root_.exteriorPower.ιMulti_ne_zero_iff _).mpr
      (hv.comp _ (Fin.castLE_injective _))

/-- Over a field, two linearly independent `d`-tuples generate the same flag line in
`FlagSpace k V d` if and only if their prefix spans agree at every step. -/
theorem span_singleton_exteriorFlagVector_eq_iff {k : Type u} {V : Type v} [Field k]
    [AddCommGroup V] [Module k V] {d : ℕ} {u v : Fin d → V}
    (hu : LinearIndependent k u) (hv : LinearIndependent k v) :
    k ∙ exteriorFlagVector k d u = k ∙ exteriorFlagVector k d v ↔
      ∀ j : Fin d,
        Submodule.span k (Set.range (u ∘ Fin.castLE j.isLt)) =
          Submodule.span k (Set.range (v ∘ Fin.castLE j.isLt)) := by
  induction d with
  | zero =>
    have huv : u = v := Subsingleton.elim u v
    simp [huv]
  | succ r ih =>
    have hu' : LinearIndependent k (u ∘ Fin.castSucc) := hu.comp _ (Fin.castSucc_injective r)
    have hv' : LinearIndependent k (v ∘ Fin.castSucc) := hv.comp _ (Fin.castSucc_injective r)
    have heq :
        (k ∙ exteriorFlagVector k (r + 1) u = k ∙ exteriorFlagVector k (r + 1) v) ↔
          k ∙ (exteriorFlagVector k r (u ∘ Fin.castSucc) ⊗ₜ[k]
              _root_.exteriorPower.ιMulti k (r + 1) u) =
            k ∙ (exteriorFlagVector k r (v ∘ Fin.castSucc) ⊗ₜ[k]
              _root_.exteriorPower.ιMulti k (r + 1) v) := by
      rw [← (Submodule.map_injective_of_injective (flagSpaceSuccEquiv k V r).injective).eq_iff]
      simp [Submodule.map_span, Set.image_singleton]
    have hfv₀ : Module.IsUnimodular k (exteriorFlagVector k r (v ∘ Fin.castSucc)) := by
      let _ := Module.addCommMonoidToAddCommGroup k (M := FlagSpace k V r)
      exact Module.isUnimodular_iff.mpr (Module.Projective.exists_dual_eq_one k
        (exteriorFlagVector_ne_zero_iff.mpr hv'))
    have hιv₀ : Module.IsUnimodular k (_root_.exteriorPower.ιMulti k (r + 1) v) :=
      Module.isUnimodular_iff.mpr (Module.Projective.exists_dual_eq_one k
        ((_root_.exteriorPower.ιMulti_ne_zero_iff v).mpr hv))
    have hι :
        (k ∙ _root_.exteriorPower.ιMulti k (r + 1) u =
            k ∙ _root_.exteriorPower.ιMulti k (r + 1) v) ↔
          Submodule.span k (Set.range u) = Submodule.span k (Set.range v) := by
      constructor
      · intro h
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
          (h ▸ Submodule.mem_span_singleton_self _)
        have hc0 : c ≠ 0 := fun h0 ↦
          ((_root_.exteriorPower.ιMulti_ne_zero_iff u).mpr hu) (by rw [← hc, h0, zero_smul])
        exact (_root_.exteriorPower.span_range_eq_of_ιMulti_eq_smul hv hc0 hc.symm).2
      · intro hspan
        obtain ⟨c, hc⟩ := _root_.exteriorPower.exists_units_smul_ιMulti_of_span_eq hu hv hspan
        rw [hc, Units.smul_def, Submodule.span_singleton_smul_eq c.isUnit]
    have hcomp (w : Fin (r + 1) → V) (i : Fin r) :
        (w ∘ Fin.castSucc) ∘ Fin.castLE i.isLt = w ∘ Fin.castLE i.castSucc.isLt := by
      funext x
      simp
    have hlast (w : Fin (r + 1) → V) :
        Set.range (w ∘ Fin.castLE (Fin.last r).isLt) = Set.range w :=
      Set.ext fun _ ↦ by simp
    rw [heq, hfv₀.span_singleton_tmul_eq_iff hιv₀, ih hu' hv', hι, Fin.forall_fin_succ']
    simp only [hcomp, hlast]

/-- Over a field, for two linearly independent `d`-tuples `u` and `v`, `exteriorFlagVector k d u`
lies in the line spanned by `exteriorFlagVector k d v` if and only if each `u j` lies in the
corresponding prefix span of `v`. -/
theorem exteriorFlagVector_mem_span_singleton_iff {k : Type u} {V : Type v} [Field k]
    [AddCommGroup V] [Module k V] {d : ℕ} {u v : Fin d → V}
    (hu : LinearIndependent k u) (hv : LinearIndependent k v) :
    exteriorFlagVector k d u ∈ k ∙ exteriorFlagVector k d v ↔
      ∀ j : Fin d, u j ∈ Submodule.span k (Set.range (v ∘ Fin.castLE j.isLt)) := by
  constructor
  · intro h j
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have hc0 : c ≠ 0 := fun h0 ↦
      (exteriorFlagVector_ne_zero_iff.mpr hu) (by rw [← hc, h0, zero_smul])
    have heq : k ∙ exteriorFlagVector k d u = k ∙ exteriorFlagVector k d v := by
      rw [← hc, Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc0)]
    have hspan := (span_singleton_exteriorFlagVector_eq_iff hu hv).mp heq j
    rw [← hspan]
    exact Submodule.subset_span ⟨⟨j, Nat.lt_succ_self j⟩, rfl⟩
  · intro hmem
    have hspan : ∀ j : Fin d,
        Submodule.span k (Set.range (u ∘ Fin.castLE j.isLt)) =
          Submodule.span k (Set.range (v ∘ Fin.castLE j.isLt)) := by
      intro j
      have hle : Submodule.span k (Set.range (u ∘ Fin.castLE j.isLt)) ≤
          Submodule.span k (Set.range (v ∘ Fin.castLE j.isLt)) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        refine Submodule.span_mono ?_ (hmem (Fin.castLE j.isLt i))
        rintro _ ⟨l, rfl⟩
        exact ⟨Fin.castLE (Nat.succ_le_succ (Fin.is_le i)) l, rfl⟩
      have hu_j : LinearIndependent k (u ∘ Fin.castLE j.isLt) :=
        hu.comp _ (Fin.castLE_injective _)
      have hv_j : LinearIndependent k (v ∘ Fin.castLE j.isLt) :=
        hv.comp _ (Fin.castLE_injective _)
      have : Module.Finite k (Submodule.span k (Set.range (v ∘ Fin.castLE j.isLt))) :=
        Module.Finite.span_of_finite k (Set.finite_range _)
      exact Submodule.eq_of_le_of_finrank_eq hle
        (by rw [finrank_span_eq_card hu_j, finrank_span_eq_card hv_j])
    rw [← (span_singleton_exteriorFlagVector_eq_iff hu hv).mpr hspan]
    exact Submodule.mem_span_singleton_self _

end TauCeti.exteriorPower
