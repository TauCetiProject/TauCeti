/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RingTheory.Perfectoid.Padic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
import Mathlib.FieldTheory.Galois.Profinite
import TauCeti.RingTheory.Perfectoid.PreTilt.TransitiveAction

/-!
# Transitivity of the Galois action on towers of roots in the tilt of `𝓞_ℂ_[p]`

Let `K` be an extension of `ℚ_[p]` inside `PadicAlgCl p`, and let `u` and `v` in the tilt of
`𝓞_ℂ_[p]` satisfy `u♯ ^ e = π = v♯ ^ e` for some `π ∈ PadicAlgCl p`. If `Gal(PadicAlgCl p / K)` is
transitive on the `(p ^ n * e)`-th roots of `π` for every `n`, some element of it maps `u` to `v`:
the levels of the towers `u` and `v` are such roots, and the Galois group is compact. This is
`IsCompact.exists_mem_preTilt_map_eq_of_transitive` for the diagram
`𝓞_ℂ_[p] ↪ ℂ_[p] ← PadicAlgCl p`.

## Main results

* `TauCeti.PadicComplexInt.exists_algEquiv_preTiltMap_eq_of_transitive`: transitivity on the roots
  at every level gives an automorphism carrying `u` to `v`.
-/

public section

open Topology

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- Let `u` and `v` in the tilt of `𝓞_ℂ_[p]` satisfy `u♯ ^ e = π` and `v♯ ^ e = u♯ ^ e` for some
`π ∈ PadicAlgCl p`. If any two `(p ^ n * e)`-th roots of `π` in `PadicAlgCl p` are conjugate over
`K`, for every `n`, then some automorphism of `PadicAlgCl p` over `K` maps `u` to `v`. -/
theorem exists_algEquiv_preTiltMap_eq_of_transitive {π : PadicAlgCl p} {e : ℕ}
    {u v : PreTilt 𝓞_ℂ_[p] p} (hu : ((u.untilt ^ e : 𝓞_ℂ_[p]) : ℂ_[p]) = (π : ℂ_[p]))
    (hv : v.untilt ^ e = u.untilt ^ e)
    (htrans : ∀ (n : ℕ) {x y : PadicAlgCl p}, x ^ (p ^ n * e) = π → y ^ (p ^ n * e) = π →
      ∃ g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p, g x = y) :
    ∃ g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p,
      PreTilt.map p (galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]) u = v := by
  -- For `e = 0` transitivity fails, as every element is a `0`-th root of `π = 1`.
  have he : e ≠ 0 := by
    rintro rfl
    have hπ : (1 : PadicAlgCl p) = π := UniformSpace.Completion.coe_inj.mp (by
      rw [← hu, pow_zero, OneMemClass.coe_one, UniformSpace.Completion.coe_one])
    obtain ⟨g, hg⟩ := htrans 0 (x := 0) (y := 1) (by simpa using hπ) (by simpa using hπ)
    exact zero_ne_one ((map_zero g).symm.trans hg)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : IsGalois K (PadicAlgCl p) := IsGalois.mk
  obtain ⟨g, -, hg⟩ :=
    isCompact_univ.exists_mem_preTilt_map_eq_of_transitive (π := π) (e := e)
      (Function.Embedding.subtype (· ∈ 𝓞_ℂ_[p])) (fun a : PadicAlgCl p ↦ (a : ℂ_[p]))
      (fun g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p ↦ (galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
      (fun g ↦ g)
      (fun g _ a b hab ↦ by
        simp only [Function.Embedding.subtype_apply] at hab ⊢
        rw [← UniformSpace.Completion.algEquiv_smul_coe, hab, RingHom.coe_coe,
          galoisEquiv_apply_coe])
      (fun n y hy ↦ by
        rw [Function.Embedding.subtype_apply]
        apply PadicComplex.exists_coe_eq_of_pow_eq_coe
          (mul_ne_zero (pow_ne_zero n hp.out.ne_zero) he)
        rw [← SubmonoidClass.coe_pow, hy, hu])
      (fun n {a b} ha hb ↦ by
        obtain ⟨g, hg⟩ := htrans n ha hb
        refine ⟨?_, ⟨g, Set.mem_univ g⟩, congrArg (fun x : PadicAlgCl p ↦ (x : ℂ_[p])) hg⟩
        simp only [← UniformSpace.Completion.algEquiv_smul_coe]
        exact isClosed_eq (continuous_smul.comp (continuous_subtypeVal.prodMk continuous_const))
          continuous_const)
      hv
  exact ⟨g, hg⟩

end TauCeti.PadicComplexInt
