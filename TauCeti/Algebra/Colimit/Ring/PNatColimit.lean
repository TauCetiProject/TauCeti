/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.DirectLimit
public import TauCeti.Data.PNat.DvdOrder

/-!
# The colimit of a semiring along an action of the positive integers

Let `ψ : ℕ+ →* (R →+* R)` be an action of the multiplicative monoid of positive integers on a
semiring `R` by ring endomorphisms. Its *colimit* `ψ.PNatColimit` is the direct limit of copies
of `R` indexed by the positive integers ordered by divisibility, the transition map from the
`m`-th copy to the `(m * k)`-th being `ψ k`. Writing `mk ψ n x` for the class of `x` in the
`n`-th copy, it is the element `ψ n⁻¹ x`: every `ψ k` becomes invertible, with inverse
`mk ψ n x ↦ mk ψ (n * k) x` (`MonoidHom.PNatColimit.ringEquiv`), and this is the universal way
of inverting all of them. For the Adams operations of an arithmetic `Λ`-ring it is the
arithmetic perfection (`TauCeti.ArithmeticLambdaStructure.Perfection`).

The index of the direct limit is `TauCeti.PNatDvd`, the positive integers with the divisibility
order, which is directed.

## Main definitions

* `MonoidHom.PNatColimit ψ`: the colimit of `R` along `ψ`.
* `MonoidHom.PNatColimit.mk ψ n`, `MonoidHom.PNatColimit.of ψ`: the maps from the stages.
* `MonoidHom.PNatColimit.lift`: the universal property of the colimit.
* `MonoidHom.PNatColimit.ringEquiv ψ k`: the automorphism of the colimit induced by `ψ k`.
* `MonoidHom.PNatColimit.map`: the map of colimits induced by an equivariant ring map.

## Main results

* `MonoidHom.PNatColimit.mk_mul_apply`: `mk ψ (m * k) (ψ k x) = mk ψ m x`.
* `MonoidHom.PNatColimit.mk_eq_mk_iff`: `mk ψ n x = mk ψ n y` iff `ψ k x = ψ k y` for some `k`.
* `MonoidHom.PNatColimit.of_bijective_iff`: the map from `R` to the colimit is bijective exactly
  when every `ψ k` is.
-/

public noncomputable section

namespace MonoidHom

open TauCeti

variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T] (ψ : ℕ+ →* (R →+* R))

/-- Successive elements of an action of `ℕ+` compose to the element of the product. -/
private theorem apply_apply (m k : ℕ+) (x : R) : ψ m (ψ k x) = ψ (m * k) x := by
  rw [map_mul, RingHom.coe_mul, Function.comp_apply]

/-- Elements of an action of `ℕ+` commute with each other. -/
private theorem apply_apply_comm (m k : ℕ+) (x : R) : ψ m (ψ k x) = ψ k (ψ m x) := by
  rw [apply_apply, apply_apply, mul_comm]

namespace PNatColimit

/-- The transition maps of the direct system defining the colimit: from the `m`-th to the `n`-th
copy of `R`, for `m ∣ n`, apply `ψ (n / m)`. -/
def transition (m n : PNatDvd) (_ : m ≤ n) : R →+* R :=
  ψ (PNat.divExact n.toPNat m.toPNat)

/-- The transition map from the `m`-th to the `n`-th copy is `ψ k` when `n = m * k`. -/
theorem transition_ofPNat {m n k : ℕ+} (hk : n = m * k)
    (h : PNatDvd.ofPNat m ≤ PNatDvd.ofPNat n) : transition ψ _ _ h = ψ k := by
  rw [transition]
  congr 1
  exact mul_left_cancel ((PNat.mul_div_exact h).trans hk)

instance directedSystem : DirectedSystem (fun _ : PNatDvd ↦ R) (transition ψ · · ·) where
  map_self {i} x := by
    rw [transition_ofPNat ψ (k := 1) (mul_one i.toPNat).symm, map_one, RingHom.coe_one,
      id_eq]
  map_map {k j i} hij hjk x := by
    obtain ⟨a, ha⟩ := hij
    obtain ⟨b, hb⟩ := hjk
    rw [transition_ofPNat ψ ha, transition_ofPNat ψ hb,
      transition_ofPNat ψ (k := a * b) (by rw [hb, ha, mul_assoc]), apply_apply, mul_comm]

end PNatColimit

/-- The *colimit* of an action `ψ` of `ℕ+` on `R` by ring endomorphisms: the direct limit of
copies of `R` indexed by the positive integers ordered by divisibility, with transition maps
`ψ k` from the `m`-th to the `(m * k)`-th copy. Every `ψ k` becomes invertible in it. It is an
abbreviation so that it inherits the (commutative) semiring or ring structure of the direct
limit. -/
abbrev PNatColimit : Type _ :=
  DirectLimit (fun _ : PNatDvd ↦ R) (PNatColimit.transition ψ)

namespace PNatColimit

/-- The map from the `n`-th copy of `R` to the colimit; `mk ψ n x` is `ψ n⁻¹ x`. -/
def mk (n : ℕ+) : R →+* ψ.PNatColimit :=
  DirectLimit.Ring.of (fun _ : PNatDvd ↦ R) (transition ψ) (PNatDvd.ofPNat n)

/-- The canonical map from `R` to the colimit, from the first copy. -/
def of : R →+* ψ.PNatColimit :=
  mk ψ 1

@[simp]
theorem mk_one : mk ψ 1 = of ψ :=
  (rfl)

variable {ψ}

/-- `mk ψ n x` is the class of the pair `⟨n, x⟩` in the quotient defining the direct limit. -/
theorem mk_def (n : ℕ+) (x : R) : mk ψ n x = ⟦⟨PNatDvd.ofPNat n, x⟩⟧ := by
  rw [mk, DirectLimit.Ring.of_apply]

/-- Every element of the colimit is `mk ψ n x` for some stage `n` and `x : R`. -/
theorem exists_eq_mk (z : ψ.PNatColimit) : ∃ (n : ℕ+) (x : R), z = mk ψ n x := by
  obtain ⟨⟨n⟩, x, rfl⟩ := DirectLimit.exists_eq_mk _ z
  exact ⟨n, x, (mk_def n x).symm⟩

/-- **The relations of the colimit.** The class of `ψ k x` in the `(m * k)`-th copy of `R` is
the class of `x` in the `m`-th. -/
@[simp]
theorem mk_mul_apply (m k : ℕ+) (x : R) : mk ψ (m * k) (ψ k x) = mk ψ m x := by
  have h := DirectLimit.Ring.of_f (G := fun _ : PNatDvd ↦ R) (f := transition ψ)
    (i := PNatDvd.ofPNat m) (j := PNatDvd.ofPNat (m * k)) (dvd_mul_right m k) x
  rwa [transition_ofPNat ψ rfl] at h

/-- The class of `ψ k x` in the `k`-th copy of `R` is the class of `x` in the first. -/
@[simp]
theorem mk_apply (k : ℕ+) (x : R) : mk ψ k (ψ k x) = of ψ x := by
  simpa using mk_mul_apply 1 k x

/-- `mk ψ (m * k) ∘ ψ k = mk ψ m`, as ring maps. -/
theorem mk_comp_apply (m k : ℕ+) : (mk ψ (m * k)).comp (ψ k) = mk ψ m :=
  RingHom.ext (mk_mul_apply m k)

/-- **Equality in the colimit.** Two elements of the same stage agree in the colimit exactly when
they agree after applying some `ψ k`. -/
theorem mk_eq_mk_iff {n : ℕ+} {x y : R} : mk ψ n x = mk ψ n y ↔ ∃ k : ℕ+, ψ k x = ψ k y := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [mk_def, mk_def] at h
    obtain ⟨i, ⟨k, hk⟩, hy, hxy⟩ := Quotient.eq.1 h
    rw [transition_ofPNat ψ hk] at hxy
    exact ⟨k, hxy⟩
  · rw [← mk_mul_apply n k x, ← mk_mul_apply n k y, hk]

theorem of_eq_of_iff {x y : R} : of ψ x = of ψ y ↔ ∃ k : ℕ+, ψ k x = ψ k y :=
  mk_eq_mk_iff

/-! ### The universal property -/

section Lift

variable (ψ) in
/-- **The universal property of the colimit.** A family of ring maps `g n : R →+* S` with
`g (m * k) ∘ ψ k = g m` induces a ring map from the colimit, sending `mk ψ n x` to `g n x`. -/
def lift (g : ℕ+ → R →+* S) (hg : ∀ m k x, g (m * k) (ψ k x) = g m x) : ψ.PNatColimit →+* S :=
  DirectLimit.Ring.lift (fun _ : PNatDvd ↦ R) (transition ψ) S (fun i ↦ g i.toPNat)
    fun i j hij x ↦ by
      obtain ⟨k, hk⟩ := hij
      rw [transition_ofPNat ψ hk]
      exact hk ▸ hg i.toPNat k x

@[simp]
theorem lift_mk (g : ℕ+ → R →+* S) (hg : ∀ m k x, g (m * k) (ψ k x) = g m x) (n : ℕ+) (x : R) :
    lift ψ g hg (mk ψ n x) = g n x :=
  (rfl)

@[simp]
theorem lift_of (g : ℕ+ → R →+* S) (hg : ∀ m k x, g (m * k) (ψ k x) = g m x) (x : R) :
    lift ψ g hg (of ψ x) = g 1 x :=
  (rfl)

/-- Ring maps out of the colimit agree once they agree on every stage. -/
@[ext]
theorem hom_ext {g₁ g₂ : ψ.PNatColimit →+* S} (h : ∀ n, g₁.comp (mk ψ n) = g₂.comp (mk ψ n)) :
    g₁ = g₂ :=
  DirectLimit.Ring.hom_ext _ fun i ↦ h i.toPNat

end Lift

/-! ### The automorphisms induced by `ψ` -/

variable (ψ) in
/-- The ring automorphism of the colimit induced by `ψ k`: it sends `mk ψ n x` to
`mk ψ n (ψ k x)`, and its inverse sends `mk ψ n x` to `mk ψ (n * k) x`. -/
def ringEquiv (k : ℕ+) : ψ.PNatColimit ≃+* ψ.PNatColimit :=
  RingEquiv.ofRingHom
    (lift ψ (fun n ↦ (mk ψ n).comp (ψ k)) fun m j x ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, apply_apply_comm, mk_mul_apply])
    (lift ψ (fun n ↦ mk ψ (n * k)) fun m j x ↦ by rw [mul_right_comm, mk_mul_apply])
    (by ext n x; simp)
    (by ext n x; simp)

@[simp]
theorem ringEquiv_mk (k n : ℕ+) (x : R) : ringEquiv ψ k (mk ψ n x) = mk ψ n (ψ k x) :=
  (rfl)

@[simp]
theorem ringEquiv_symm_mk (k n : ℕ+) (x : R) :
    (ringEquiv ψ k).symm (mk ψ n x) = mk ψ (n * k) x :=
  (rfl)

/-- The map from `R` to its colimit intertwines `ψ k` with the induced automorphism. -/
@[simp]
theorem ringEquiv_of (k : ℕ+) (x : R) : ringEquiv ψ k (of ψ x) = of ψ (ψ k x) :=
  ringEquiv_mk k 1 x

@[simp]
theorem ringEquiv_symm_of (k : ℕ+) (x : R) : (ringEquiv ψ k).symm (of ψ x) = mk ψ k x := by
  rw [← mk_one, ringEquiv_symm_mk, one_mul]

/-- `of ψ` is injective exactly when every `ψ k` is. -/
theorem of_injective_iff : Function.Injective (of ψ) ↔ ∀ k, Function.Injective (ψ k) := by
  refine ⟨fun h k x y hxy ↦ h (of_eq_of_iff.2 ⟨k, hxy⟩), fun h x y hxy ↦ ?_⟩
  obtain ⟨k, hk⟩ := of_eq_of_iff.1 hxy
  exact h k hk

/-- **Invertible endomorphisms need no colimit**: `of ψ` is bijective exactly when every `ψ k`
is. -/
theorem of_bijective_iff : Function.Bijective (of ψ) ↔ ∀ k, Function.Bijective (ψ k) := by
  refine ⟨fun h k ↦ ⟨of_injective_iff.1 h.1 k, fun x ↦ ?_⟩, fun h ↦
    ⟨of_injective_iff.2 fun k ↦ (h k).1, fun z ↦ ?_⟩⟩
  · -- `mk ψ k x` comes from some `y`, and then `x = ψ k y` because `ψ` is injective.
    obtain ⟨y, hy⟩ := h.2 (mk ψ k x)
    rw [← mk_apply k y, mk_eq_mk_iff] at hy
    obtain ⟨j, hj⟩ := hy
    exact ⟨y, of_injective_iff.1 h.1 j hj⟩
  · obtain ⟨n, x, rfl⟩ := exists_eq_mk z
    obtain ⟨y, rfl⟩ := (h n).2 x
    exact ⟨y, (mk_apply n y).symm⟩

/-! ### Functoriality -/

section Map

variable {χ : ℕ+ →* (S →+* S)} {ω : ℕ+ →* (T →+* T)}

variable (ψ χ) in
/-- The map of colimits induced by a ring map `g : R →+* S` intertwining `ψ` with `χ`; it sends
`mk ψ n x` to `mk χ n (g x)`. -/
def map (g : R →+* S) (hg : ∀ k x, g (ψ k x) = χ k (g x)) : ψ.PNatColimit →+* χ.PNatColimit :=
  lift ψ (fun n ↦ (mk χ n).comp g) fun m k x ↦ by simp [hg]

@[simp]
theorem map_mk (g : R →+* S) (hg : ∀ k x, g (ψ k x) = χ k (g x)) (n : ℕ+) (x : R) :
    map ψ χ g hg (mk ψ n x) = mk χ n (g x) :=
  (rfl)

@[simp]
theorem map_of (g : R →+* S) (hg : ∀ k x, g (ψ k x) = χ k (g x)) (x : R) :
    map ψ χ g hg (of ψ x) = of χ (g x) :=
  (rfl)

@[simp]
theorem map_id : map ψ ψ (RingHom.id R) (fun _ _ ↦ rfl) = RingHom.id _ := by
  ext n x
  simp

theorem map_comp (g : R →+* S) (hg : ∀ k x, g (ψ k x) = χ k (g x)) (h : S →+* T)
    (hh : ∀ k x, h (χ k x) = ω k (h x)) :
    map ψ ω (h.comp g) (fun k x ↦ by simp [hg, hh]) = (map χ ω h hh).comp (map ψ χ g hg) := by
  ext n x
  simp

end Map

end PNatColimit

end MonoidHom
