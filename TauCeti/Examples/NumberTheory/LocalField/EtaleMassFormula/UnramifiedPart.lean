/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.IntermediateField.Isomorphic
public import TauCeti.NumberTheory.LocalField.MassFormula.Quadratic.PadicTwo
public import TauCeti.NumberTheory.LocalField.Unramified.IntermediateField
import TauCeti.FieldTheory.IntermediateField.Quadratic

/-!
# Checks: the unramified part and the automorphism count

Checks of the decomposition of a finite subextension `L` of the separable closure of a
nonarchimedean local field `K` by its unramified part `L ⊓ K^{ur} = K_{f(L/K)}`
(`IntermediateField.inf_maximalUnramifiedExtension`), and of the automorphism count
`#Aut_K(L) = #Aut_{K_f}(L) · #Stab([L])` along it (`IntermediateField.natCard_algEquiv_eq_mul`).

* The finiteness of `L` is needed: `K^{ur}` is its own unramified part, but it is infinite over
  `K`, so its totalized residue degree is `0` and `K_0 = K ≠ K^{ur}`.
* `K` is its own unramified part `K_1`, and so is the totally ramified `ℚ_2(i)`
  (`IntermediateField.inf_maximalUnramifiedExtension_eq_bot_iff`), while `K_f` is its own
  unramified part.
* For the unramified `L = K_f`, the count reads `f = 1 · f`, and `K_f` is the only subextension in
  its isomorphism class, giving the orbit count `1 · f = f`.
* For `L = ℚ_2(ζ_12) = ℚ_4(i)`, the compositum of the unramified quadratic extension
  `ℚ_4 = ℚ_2(√-3)` and the ramified `ℚ_2(i)`, the degree is `4` and the residue degree `2`
  (`TauCeti.inertiaDegree_unramifiedExtension_two_sup_adjoin_padicTwo`). It is Galois over `ℚ_2`,
  so its class over `ℚ_4` is fixed by `Gal(ℚ_4/ℚ_2)` and the count reads `4 = 2 · 2`
  (`TauCeti.natCard_algEquiv_extendScalars_unramifiedExtension_two_sup_adjoin_padicTwo`,
  `TauCeti.natCard_extends_unramifiedExtension_two_sup_adjoin_padicTwo`).

## References

* M. Bhargava, *Mass formulae for extensions of local fields, and conjectures on the density of
  number field discriminants*, IMRN **2007**, rnm052, §2.
* J.-P. Serre, *Local Fields*, Chapter III, §5.
-/

public section
noncomputable section

open ValuativeRel IntermediateField

namespace TauCeti

section General

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The finiteness hypothesis of `IntermediateField.inf_maximalUnramifiedExtension` is needed:
for `L = K^{ur}`, infinite over `K`, the intersection `L ⊓ K^{ur}` is `K^{ur}`, while the
canonical unramified extension of its totalized residue degree `0` is `K`. -/
example : maximalUnramifiedExtension K (SeparableClosure K) ⊓
      maximalUnramifiedExtension K (SeparableClosure K) ≠
    unramifiedExtension K (SeparableClosure K)
      (maximalUnramifiedExtension K (SeparableClosure K)).inertiaDegree := by
  rw [inf_idem, inertiaDegree_maximalUnramifiedExtension, unramifiedExtension_zero]
  intro h
  apply not_finiteDimensional_maximalUnramifiedExtension (K := K) (Ω := SeparableClosure K)
  rw [h]
  infer_instance

/-- `K` is its own unramified part: `⊥ ⊓ K^{ur} = K_1`. -/
example : (⊥ : IntermediateField K (SeparableClosure K)) ⊓
    maximalUnramifiedExtension K (SeparableClosure K) =
      unramifiedExtension K (SeparableClosure K) 1 := by
  rw [inf_maximalUnramifiedExtension, inertiaDegree_bot]

/-- The unramified extension `K_f` is its own unramified part. -/
example {f : ℕ} (hf : f ≠ 0) : unramifiedExtension K (SeparableClosure K) f ⊓
    maximalUnramifiedExtension K (SeparableClosure K) =
      unramifiedExtension K (SeparableClosure K) f := by
  rw [inf_maximalUnramifiedExtension, inertiaDegree_unramifiedExtension hf]

/-- The automorphism count for `L = K`: `1 = 1 · 1`. -/
example : Nat.card ((⊥ : IntermediateField K (SeparableClosure K)) ≃ₐ[K]
      (⊥ : IntermediateField K (SeparableClosure K))) = 1 ∧
    (⊥ : IntermediateField K (SeparableClosure K)).inertiaDegree = 1 := by
  rw [IsGalois.card_aut_eq_finrank, IntermediateField.finrank_bot, inertiaDegree_bot]
  exact ⟨rfl, rfl⟩

/-- The automorphism count for the unramified `L = K_f`: `f = 1 · f`, since `K_f` has no
automorphism over its own unramified part. -/
example {f : ℕ} (hf : f ≠ 0) :
    Nat.card (extendScalars
        (unramifiedExtension K (SeparableClosure K) f).unramifiedExtension_inertiaDegree_le ≃ₐ[
        unramifiedExtension K (SeparableClosure K)
          (unramifiedExtension K (SeparableClosure K) f).inertiaDegree]
        extendScalars
          (unramifiedExtension K (SeparableClosure K) f).unramifiedExtension_inertiaDegree_le) =
      1 := by
  have h := natCard_algEquiv_eq_mul_inertiaDegree_of_normal
    (unramifiedExtension K (SeparableClosure K) f)
  rw [natCard_algEquiv_unramifiedExtension hf] at h
  exact Nat.eq_of_mul_eq_mul_right (IntermediateField.inertiaDegree_pos _)
    (h.symm.trans (by rw [one_mul, inertiaDegree_unramifiedExtension hf]))

/-- The orbit count for the unramified `L = K_f`: `K_f` is alone in its isomorphism class, so the
count reads `1 · f = f`. -/
example {f : ℕ} (hf : f ≠ 0) :
    {M : IntermediateField K (SeparableClosure K) |
        Nonempty (unramifiedExtension K (SeparableClosure K) f ≃ₐ[K] M)}.ncard = 1 ∧
      Nat.card (unramifiedExtension K (SeparableClosure K) f ≃ₐ[K]
        unramifiedExtension K (SeparableClosure K) f) = f := by
  rw [setOf_isomorphic_eq_singleton_of_normal, Set.ncard_singleton,
    natCard_algEquiv_unramifiedExtension hf]
  exact ⟨rfl, rfl⟩

end General

/-- `ℚ_2(i)` is a totally ramified quadratic extension of `ℚ_2`. -/
private theorem adjoin_mem_totallyRamifiedOfDegree_two_padicTwo {x : SeparableClosure ℚ_[2]}
    (hx : x ^ 2 = -1) : ℚ_[2]⟮x⟯ ∈ totallyRamifiedOfDegree ℚ_[2] 2 := by
  obtain ⟨y₂, hy₂⟩ := IsSepClosed.exists_pow_nat_eq (-5 : SeparableClosure ℚ_[2]) 2
  obtain ⟨y₃, hy₃⟩ := IsSepClosed.exists_pow_nat_eq (2 : SeparableClosure ℚ_[2]) 2
  obtain ⟨y₄, hy₄⟩ := IsSepClosed.exists_pow_nat_eq (-2 : SeparableClosure ℚ_[2]) 2
  obtain ⟨y₅, hy₅⟩ := IsSepClosed.exists_pow_nat_eq (10 : SeparableClosure ℚ_[2]) 2
  obtain ⟨y₆, hy₆⟩ := IsSepClosed.exists_pow_nat_eq (-10 : SeparableClosure ℚ_[2]) 2
  rw [totallyRamifiedOfDegree_two_eq_padicTwo hx hy₂ hy₃ hy₄ hy₅ hy₆]
  simp

/-- `ℚ_2(i)` has unramified part `ℚ_2`. -/
example {x : SeparableClosure ℚ_[2]} (hx : x ^ 2 = -1) :
    ℚ_[2]⟮x⟯ ⊓ maximalUnramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) = ⊥ := by
  have hL := mem_totallyRamifiedOfDegree_iff.1 (adjoin_mem_totallyRamifiedOfDegree_two_padicTwo hx)
  have := hL.2.finite
  exact (inf_maximalUnramifiedExtension_eq_bot_iff _).2 hL.2

/-- A square root of `-1` does not lie in `ℚ_4`: the ramified `ℚ_2(i)` is not contained in the
maximal unramified extension. -/
private theorem notMem_unramifiedExtension_two_padicTwo {x : SeparableClosure ℚ_[2]}
    (hx : x ^ 2 = -1) : x ∉ unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) 2 := fun h ↦ by
  have := eq_one_of_mem_totallyRamifiedOfDegree_of_le_maximalUnramifiedExtension
    (adjoin_mem_totallyRamifiedOfDegree_two_padicTwo hx)
    ((adjoin_simple_le_iff.2 h).trans
      (unramifiedExtension_le_maximalUnramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) 2))
  omega

/-- **`ℚ_2(ζ_12) = ℚ_4(i)` has degree four** over `ℚ_2`. -/
theorem finrank_unramifiedExtension_two_sup_adjoin_padicTwo {x : SeparableClosure ℚ_[2]}
    (hx : x ^ 2 = -1) :
    Module.finrank ℚ_[2]
      (unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) 2 ⊔ ℚ_[2]⟮x⟯ :
        IntermediateField ℚ_[2] (SeparableClosure ℚ_[2])) = 4 := by
  have hx2 : x ^ 2 ∈ unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) 2 := by
    rw [hx]
    exact neg_mem (one_mem _)
  rw [finrank_sup_adjoin_simple_eq_mul_two _ hx2 (notMem_unramifiedExtension_two_padicTwo hx),
    finrank_unramifiedExtension two_ne_zero]

/-- **`ℚ_2(ζ_12) = ℚ_4(i)` has residue degree two** over `ℚ_2`: its unramified part contains
`ℚ_4`, and it is not the unramified quartic extension, since it contains the ramified `ℚ_2(i)`. -/
theorem inertiaDegree_unramifiedExtension_two_sup_adjoin_padicTwo {x : SeparableClosure ℚ_[2]}
    (hx : x ^ 2 = -1) :
    (unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) 2 ⊔ ℚ_[2]⟮x⟯ :
      IntermediateField ℚ_[2] (SeparableClosure ℚ_[2])).inertiaDegree = 2 := by
  set L : IntermediateField ℚ_[2] (SeparableClosure ℚ_[2]) :=
    unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) 2 ⊔ ℚ_[2]⟮x⟯
  have hrank : Module.finrank ℚ_[2] L = 4 := finrank_unramifiedExtension_two_sup_adjoin_padicTwo hx
  have : Module.Finite ℚ_[2] L := Module.finite_of_finrank_pos (by omega)
  have hdvd : L.inertiaDegree ∣ 4 := hrank ▸ L.inertiaDegree_dvd_finrank
  -- `ℚ_4 ≤ L` is unramified, so it lies in the unramified part `K_f` of `L`.
  have hle : unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) 2 ≤
      unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) L.inertiaDegree := by
    rw [← L.inf_maximalUnramifiedExtension]
    exact le_inf le_sup_left
      (unramifiedExtension_le_maximalUnramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) 2)
  have h2 := finrank_le_of_le_right hle
  rw [finrank_unramifiedExtension two_ne_zero,
    finrank_unramifiedExtension L.inertiaDegree_pos.ne'] at h2
  -- The ramified `ℚ_2(i) ≤ L` does not lie in the unramified quartic extension.
  have h4 : L.inertiaDegree ≠ 4 := fun h ↦ by
    have hL := L.inertiaDegree_eq_finrank_iff.1 (h.trans hrank.symm)
    rw [hrank] at hL
    have := eq_one_of_mem_totallyRamifiedOfDegree_of_le_maximalUnramifiedExtension
      (adjoin_mem_totallyRamifiedOfDegree_two_padicTwo hx)
      ((le_sup_right.trans hL.le).trans
        (unramifiedExtension_le_maximalUnramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) 4))
    omega
  have := Nat.le_of_dvd four_pos hdvd
  interval_cases L.inertiaDegree <;> simp_all

/-- `ℚ_2(ζ_12) = ℚ_4(i)` is normal over `ℚ_2`, as the compositum of two quadratic extensions. -/
private theorem normal_unramifiedExtension_two_sup_adjoin_padicTwo {x : SeparableClosure ℚ_[2]}
    (hx : x ^ 2 = -1) :
    Normal ℚ_[2] (unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) 2 ⊔ ℚ_[2]⟮x⟯ :
      IntermediateField ℚ_[2] (SeparableClosure ℚ_[2])) := by
  have : Algebra.IsQuadraticExtension ℚ_[2] ℚ_[2]⟮x⟯ :=
    ⟨(mem_totallyRamifiedOfDegree_iff.1 (adjoin_mem_totallyRamifiedOfDegree_two_padicTwo hx)).1⟩
  infer_instance

/-- **The orbit count for `ℚ_2(ζ_12)`**: it is normal over `ℚ_2`, so it is alone in its
isomorphism class and has `4` automorphisms, `1 · 4 = 4`. -/
theorem natCard_algEquiv_unramifiedExtension_two_sup_adjoin_padicTwo
    {x : SeparableClosure ℚ_[2]} (hx : x ^ 2 = -1) :
    Nat.card ((unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) 2 ⊔ ℚ_[2]⟮x⟯ :
        IntermediateField ℚ_[2] (SeparableClosure ℚ_[2])) ≃ₐ[ℚ_[2]]
      (unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) 2 ⊔ ℚ_[2]⟮x⟯ :
        IntermediateField ℚ_[2] (SeparableClosure ℚ_[2]))) = 4 := by
  set L : IntermediateField ℚ_[2] (SeparableClosure ℚ_[2]) :=
    unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) 2 ⊔ ℚ_[2]⟮x⟯
  have hrank : Module.finrank ℚ_[2] L = 4 := finrank_unramifiedExtension_two_sup_adjoin_padicTwo hx
  have : FiniteDimensional ℚ_[2] L := Module.finite_of_finrank_pos (by omega)
  have : Normal ℚ_[2] L := normal_unramifiedExtension_two_sup_adjoin_padicTwo hx
  have h := ncard_isomorphic_mul_natCard_algEquiv_of_isSepClosed ℚ_[2] L (SeparableClosure ℚ_[2])
  rwa [setOf_isomorphic_eq_singleton_of_normal, Set.ncard_singleton, one_mul, hrank] at h

/-- **The automorphism count for `ℚ_2(ζ_12)` over its unramified part**: `ℚ_4(i)` has `2`
automorphisms over `ℚ_4`. -/
theorem natCard_algEquiv_extendScalars_unramifiedExtension_two_sup_adjoin_padicTwo
    {x : SeparableClosure ℚ_[2]} (hx : x ^ 2 = -1) :
    Nat.card (extendScalars (unramifiedExtension_inertiaDegree_le
          (unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) 2 ⊔ ℚ_[2]⟮x⟯)) ≃ₐ[
        unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2])
          (unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) 2 ⊔ ℚ_[2]⟮x⟯).inertiaDegree]
        extendScalars (unramifiedExtension_inertiaDegree_le
          (unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) 2 ⊔ ℚ_[2]⟮x⟯))) = 2 := by
  set L : IntermediateField ℚ_[2] (SeparableClosure ℚ_[2]) :=
    unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) 2 ⊔ ℚ_[2]⟮x⟯
  have : Normal ℚ_[2] L := normal_unramifiedExtension_two_sup_adjoin_padicTwo hx
  have h := L.natCard_algEquiv_eq_mul_inertiaDegree_of_normal
  rw [natCard_algEquiv_unramifiedExtension_two_sup_adjoin_padicTwo hx] at h
  exact Nat.eq_of_mul_eq_mul_right (IntermediateField.inertiaDegree_pos _)
    (h.symm.trans (by rw [inertiaDegree_unramifiedExtension_two_sup_adjoin_padicTwo hx]))

/-- **The class of `ℚ_2(ζ_12)` over `ℚ_4` is fixed**: both automorphisms of `ℚ_4` extend to
`ℚ_4(i)`, so the automorphism count reads `4 = 2 · 2`. -/
theorem natCard_extends_unramifiedExtension_two_sup_adjoin_padicTwo
    {x : SeparableClosure ℚ_[2]} (hx : x ^ 2 = -1) :
    Nat.card {τ : unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2])
          (unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) 2 ⊔ ℚ_[2]⟮x⟯).inertiaDegree ≃ₐ[ℚ_[2]]
        unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2])
          (unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) 2 ⊔ ℚ_[2]⟮x⟯).inertiaDegree //
      ∃ σ : ↥(unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) 2 ⊔ ℚ_[2]⟮x⟯) ≃ₐ[ℚ_[2]]
          ↥(unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) 2 ⊔ ℚ_[2]⟮x⟯), ∀ y,
        (σ ⟨y.val, unramifiedExtension_inertiaDegree_le
          (unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) 2 ⊔ ℚ_[2]⟮x⟯) y.property⟩ :
          SeparableClosure ℚ_[2]) = τ y} = 2 := by
  have h := natCard_algEquiv_eq_mul
    (unramifiedExtension ℚ_[2] (SeparableClosure ℚ_[2]) 2 ⊔ ℚ_[2]⟮x⟯)
  rw [natCard_algEquiv_unramifiedExtension_two_sup_adjoin_padicTwo hx,
    natCard_algEquiv_extendScalars_unramifiedExtension_two_sup_adjoin_padicTwo hx] at h
  exact Nat.eq_of_mul_eq_mul_left two_pos h.symm

end TauCeti
