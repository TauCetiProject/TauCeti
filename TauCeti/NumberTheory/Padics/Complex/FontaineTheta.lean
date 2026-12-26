/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.CoeffRing
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RingTheory.Perfectoid.Padic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.WittVector.Tensor.Map

import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Fontaine's specialization map on `W(PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O`

Given a coefficient ring `O : PadicAlgCl.CoeffRing p`, this file constructs the ring homomorphism
`TauCeti.PadicComplexInt.fontaineThetaTensor O : W(PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O →+* ℂ_[p]`
induced by Fontaine's map `θ : W(PreTilt 𝓞_ℂ_[p] p) →+* 𝓞_ℂ_[p]` and the canonical inclusion
`O ⊆ PadicAlgCl p ↪ ℂ_[p]`, together with its evaluation lemmas on pure tensors and continuity of
Galois orbits.

## Main results

* `TauCeti.PadicComplexInt.fontaineThetaTensor`: the specialization ring homomorphism
  `W(PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O →+* ℂ_[p]`.
* `TauCeti.PadicComplexInt.fontaineThetaTensor_tmul`, `fontaineThetaTensor_one_tmul`, and
  `fontaineThetaTensor_mapTensor_tmul`: evaluation and Galois naturality on pure tensors.
* `TauCeti.PadicComplexInt.eventually_fontaineThetaTensor_mapTensor`: for each tensor, the
  specialization intertwines Galois actions near the identity.
* `TauCeti.PadicComplexInt.continuous_fontaineThetaTensor_mapTensor`: continuity of the Galois
  orbit `s ↦ fontaineThetaTensor O (s • z)`.
* `TauCeti.PadicComplexInt.fontaineThetaTensor_mapTensor_eq_smul_of_fixed_coeffRing`: Galois
  equivariance on automorphisms fixing the coefficient ring.

## Provenance

Adapted from `New.Period.exists_period_of_character` in `src/Lib/PadicHodge/Characters.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped TensorProduct WittVector

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime]

section

private noncomputable local instance padicIntAlgebraPadicComplex : Algebra ℤ_[p] ℂ_[p] :=
  ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra

private noncomputable def fontaineThetaAlgHom
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))] :
    WittVector p (PreTilt 𝓞_ℂ_[p] p) →ₐ[ℤ_[p]] ℂ_[p] where
  toRingHom := 𝓞_ℂ_[p].subtype.comp (WittVector.fontaineTheta 𝓞_ℂ_[p] p)
  commutes' r := by
    have h1 := DFunLike.congr_fun
      (PadicInt.ringHom_eq_of_isHausdorff
        ((WittVector.fontaineTheta 𝓞_ℂ_[p] p).comp
          (algebraMap ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))))
        (PadicComplex.integralCoefficientMap p)) r
    exact (congrArg (fun a : 𝓞_ℂ_[p] ↦ (a : ℂ_[p])) h1).trans
      (PadicComplex.integralCoefficientMap_coe p r)

private lemma fontaineThetaAlgHom_apply [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (w : WittVector p (PreTilt 𝓞_ℂ_[p] p)) :
    fontaineThetaAlgHom w = (WittVector.fontaineTheta 𝓞_ℂ_[p] p w : ℂ_[p]) :=
  rfl

private noncomputable def coeffRingAlgHom (O : PadicAlgCl.CoeffRing p) :
    O.val →ₐ[ℤ_[p]] ℂ_[p] where
  toRingHom := (algebraMap (PadicAlgCl p) ℂ_[p]).comp O.val.val.toRingHom
  commutes' r := by
    simp [RingHom.algebraMap_toAlgebra,
      IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p),
      ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]]

private lemma coeffRingAlgHom_apply (O : PadicAlgCl.CoeffRing p) (o : O.val) :
    coeffRingAlgHom O o = algebraMap (PadicAlgCl p) ℂ_[p] (o : PadicAlgCl p) :=
  rfl

/-- The ring homomorphism `W(PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O →+* ℂ_[p]` induced by Fontaine's
map `θ` and the inclusion `O ⊆ PadicAlgCl p ↪ ℂ_[p]`. -/
noncomputable def fontaineThetaTensor
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (O : PadicAlgCl.CoeffRing p) :
    WittVector p (PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O.val →+* ℂ_[p] :=
  (Algebra.TensorProduct.lift fontaineThetaAlgHom (coeffRingAlgHom O)
    (fun _ _ ↦ Commute.all _ _)).toRingHom

/-- On pure tensors, `fontaineThetaTensor` multiplies Fontaine's `θ` by the inclusion of `O`. -/
@[simp]
theorem fontaineThetaTensor_tmul
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (O : PadicAlgCl.CoeffRing p) (w : WittVector p (PreTilt 𝓞_ℂ_[p] p)) (o : O.val) :
    fontaineThetaTensor O (w ⊗ₜ[ℤ_[p]] o) =
      (WittVector.fontaineTheta 𝓞_ℂ_[p] p w : ℂ_[p]) *
        algebraMap (PadicAlgCl p) ℂ_[p] (o : PadicAlgCl p) := by
  rw [fontaineThetaTensor, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Algebra.TensorProduct.lift_tmul, fontaineThetaAlgHom_apply, coeffRingAlgHom_apply]

end

/-- On `1 ⊗ₜ o`, `fontaineThetaTensor` is the canonical inclusion `O → ℂ_[p]`. -/
theorem fontaineThetaTensor_one_tmul
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (O : PadicAlgCl.CoeffRing p) (o : O.val) :
    fontaineThetaTensor O (1 ⊗ₜ[ℤ_[p]] o) =
      algebraMap (PadicAlgCl p) ℂ_[p] (o : PadicAlgCl p) := by
  simp [fontaineThetaTensor_tmul]

/-- Galois naturality of `fontaineThetaTensor` on pure tensors. -/
theorem fontaineThetaTensor_mapTensor_tmul
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (O : PadicAlgCl.CoeffRing p) (s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (w : WittVector p (PreTilt 𝓞_ℂ_[p] p)) (o : O.val) :
    fontaineThetaTensor O
        (TauCeti.WittVector.mapTensor p O.val (PreTilt.map p (galoisEquiv s).toRingHom)
          (w ⊗ₜ[ℤ_[p]] o)) =
      s • ((WittVector.fontaineTheta 𝓞_ℂ_[p] p w : 𝓞_ℂ_[p]) : ℂ_[p]) *
        algebraMap (PadicAlgCl p) ℂ_[p] (o : PadicAlgCl p) := by
  rw [TauCeti.WittVector.mapTensor_tmul, fontaineThetaTensor_tmul, WittVector.theta_natural]
  exact congrArg (· * algebraMap (PadicAlgCl p) ℂ_[p] (o : PadicAlgCl p))
    (galoisEquiv_apply_coe s (WittVector.fontaineTheta 𝓞_ℂ_[p] p w))

/-- For any `z ∈ W(PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O`, the Galois orbit
`s ↦ fontaineThetaTensor O (s • z)` is continuous on `Gal(PadicAlgCl p / ℚ_[p])`. -/
theorem continuous_fontaineThetaTensor_mapTensor
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (O : PadicAlgCl.CoeffRing p) (z : WittVector p (PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O.val) :
    Continuous fun s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦
      fontaineThetaTensor O
        (TauCeti.WittVector.mapTensor p O.val (PreTilt.map p (galoisEquiv s).toRingHom) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul w o =>
    simp_rw [fontaineThetaTensor_mapTensor_tmul]
    fun_prop
  | add x y hx hy =>
    simp_rw [map_add]
    exact hx.add hy

open Filter Topology in
/-- For each tensor, specialization by `θ` commutes with the Galois action near the identity.
The neighbourhood may depend on the algebraic coefficients in the tensor. -/
theorem eventually_fontaineThetaTensor_mapTensor
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (O : PadicAlgCl.CoeffRing p) (z : WittVector p (PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O.val) :
    ∀ᶠ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p in 𝓝 1,
      fontaineThetaTensor O
        (TauCeti.WittVector.mapTensor p O.val (PreTilt.map p (galoisEquiv g).toRingHom) z) =
          g • fontaineThetaTensor O z := by
  induction z using TensorProduct.inductionOn with
  | tmul w o =>
    have ho := PadicComplex.mem_range_coe_iff_eventually_smul_eq
      (x := ((o : PadicAlgCl p) : ℂ_[p])) |>.mp ⟨(o : PadicAlgCl p), rfl⟩
    filter_upwards [ho] with g hg
    rw [fontaineThetaTensor_mapTensor_tmul, fontaineThetaTensor_tmul,
      PadicComplex.algEquiv_smul_mul, ← PadicComplex.coe_eq, hg]
  | add x y hx hy =>
    filter_upwards [hx, hy] with g hg hg'
    rw [map_add, map_add, map_add, PadicComplex.algEquiv_smul_add, hg, hg']

/-- On automorphisms fixing the coefficient ring, the theta specialization commutes with
the Galois action on the Witt-vector factor. -/
theorem fontaineThetaTensor_mapTensor_eq_smul_of_fixed_coeffRing
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (O : PadicAlgCl.CoeffRing p) (s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (hs : ∀ o : O.val, s (o : PadicAlgCl p) = o)
    (z : WittVector p (PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O.val) :
    fontaineThetaTensor O
        (TauCeti.WittVector.mapTensor p O.val (PreTilt.map p (galoisEquiv s).toRingHom) z) =
      s • fontaineThetaTensor O z := by
  induction z using TensorProduct.inductionOn with
  | tmul w o =>
    rw [fontaineThetaTensor_mapTensor_tmul, fontaineThetaTensor_tmul,
      PadicComplex.algEquiv_smul_mul]
    congr 1
    rw [UniformSpace.Completion.algebraMap_def, Algebra.algebraMap_self_apply,
      UniformSpace.Completion.algEquiv_smul_coe, hs o]
  | add x y hx hy =>
    simp only [map_add, PadicComplex.algEquiv_smul_add, hx, hy]

end TauCeti.PadicComplexInt
