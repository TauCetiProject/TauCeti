/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import TauCeti.Algebra.Ring.Action.End
public import TauCeti.RingTheory.LaurentSeries.RamificationIndex

import TauCeti.RingTheory.RingHom.FaithfullyFlat
import TauCeti.RingTheory.RingHom.Pure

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

The index of the direct limit is `TauCeti.RamificationIndex`, the positive integers with the
divisibility order, which is directed.

The construction and its API are modelled on `RingHom.IterateColimit`, the colimit along the
iterates of a single ring endomorphism, indexed by `ℕ`; here a whole commuting family of
endomorphisms is inverted at once.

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
* `MonoidHom.PNatColimit.faithfullyFlat_of_iff`: for a commutative ring `R`, the map from `R` to
  the colimit is faithfully flat exactly when every `ψ k` is.
-/

public noncomputable section

namespace MonoidHom

open TauCeti

variable {R S T : Type*} [NonAssocSemiring R] [NonAssocSemiring S] [NonAssocSemiring T]
  (ψ : ℕ+ →* (R →+* R))

namespace PNatColimit

/-- The transition maps of the direct system defining the colimit: from the `m`-th to the `n`-th
copy of `R`, for `m ∣ n`, apply `ψ (n / m)`. -/
def transition (m n : RamificationIndex) (h : m ≤ n) : R →+* R :=
  ψ (RamificationIndex.transitionDegree h)

/-- The transition map from the `m`-th to the `n`-th copy is `ψ k` when `n = m * k`. -/
theorem transition_eq {m n k : ℕ+} (hk : n = m * k)
    (h : RamificationIndex.mk m ≤ RamificationIndex.mk n) : transition ψ _ _ h = ψ k := by
  rw [transition]
  congr 1
  exact mul_left_cancel ((RamificationIndex.mul_transitionDegree h).trans hk)

instance directedSystem :
    DirectedSystem (fun _ : RamificationIndex ↦ R) (transition ψ · · ·) where
  map_self {i} x := by
    rw [transition, RamificationIndex.transitionDegree_refl, map_one, RingHom.coe_one, id_eq]
  map_map {k j i} hij hjk x := by
    rw [transition, transition, transition, ← map_mul_apply, mul_comm,
      RamificationIndex.transitionDegree_trans]

end PNatColimit

/-- The *colimit* of an action `ψ` of `ℕ+` on `R` by ring endomorphisms: the direct limit of
copies of `R` indexed by the positive integers ordered by divisibility, with transition maps
`ψ k` from the `m`-th to the `(m * k)`-th copy. Every `ψ k` becomes invertible in it. It is an
abbreviation so that it inherits the ring structure of the direct limit, which is as rich as
that of `R`. -/
abbrev PNatColimit : Type _ :=
  DirectLimit (fun _ : RamificationIndex ↦ R) (PNatColimit.transition ψ)

namespace PNatColimit

/-- The map from the `n`-th copy of `R` to the colimit; `mk ψ n x` is `ψ n⁻¹ x`. -/
def mk (n : ℕ+) : R →+* ψ.PNatColimit :=
  DirectLimit.Ring.of (fun _ : RamificationIndex ↦ R) (transition ψ) ⟨n⟩

/-- The canonical map from `R` to the colimit, from the first copy. -/
def of : R →+* ψ.PNatColimit :=
  mk ψ 1

@[simp]
theorem mk_one : mk ψ 1 = of ψ :=
  (rfl)

variable {ψ}

/-- `mk ψ n x` is the class of the pair `⟨n, x⟩` in the quotient defining the direct limit. -/
theorem mk_def (n : ℕ+) (x : R) : mk ψ n x = ⟦⟨⟨n⟩, x⟩⟧ := by
  rw [mk, DirectLimit.Ring.of_apply]

/-- Every element of the colimit is `mk ψ n x` for some stage `n` and `x : R`. -/
theorem exists_eq_mk (z : ψ.PNatColimit) : ∃ (n : ℕ+) (x : R), z = mk ψ n x := by
  obtain ⟨⟨n⟩, x, rfl⟩ := DirectLimit.exists_eq_mk _ z
  exact ⟨n, x, (mk_def n x).symm⟩

/-- **The relations of the colimit.** The class of `ψ k x` in the `(m * k)`-th copy of `R` is
the class of `x` in the `m`-th. -/
@[simp]
theorem mk_mul_apply (m k : ℕ+) (x : R) : mk ψ (m * k) (ψ k x) = mk ψ m x := by
  have h := DirectLimit.Ring.of_f (G := fun _ : RamificationIndex ↦ R) (f := transition ψ)
    (i := ⟨m⟩) (j := ⟨m * k⟩) (dvd_mul_right m k) x
  rwa [transition_eq ψ rfl] at h

/-- The class of `ψ k x` in the `k`-th copy of `R` is the class of `x` in the first. -/
@[simp]
theorem mk_apply (k : ℕ+) (x : R) : mk ψ k (ψ k x) = of ψ x := by
  simpa using mk_mul_apply 1 k x

/-- `mk ψ (m * k) ∘ ψ k = mk ψ m`, as ring maps. -/
theorem mk_mul_comp_eq_mk (m k : ℕ+) : (mk ψ (m * k)).comp (ψ k) = mk ψ m :=
  RingHom.ext (mk_mul_apply m k)

/-- **Equality in the colimit.** Two elements of the same stage agree in the colimit exactly when
they agree after applying some `ψ k`. -/
theorem mk_eq_mk_iff {n : ℕ+} {x y : R} : mk ψ n x = mk ψ n y ↔ ∃ k : ℕ+, ψ k x = ψ k y := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [mk_def, mk_def] at h
    obtain ⟨i, ⟨k, hk⟩, hy, hxy⟩ := Quotient.eq.1 h
    rw [transition_eq ψ hk] at hxy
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
  DirectLimit.Ring.lift (fun _ : RamificationIndex ↦ R) (transition ψ) S (fun i ↦ g i.toPNat)
    fun i j hij x ↦ by
      obtain ⟨k, hk⟩ := hij
      rw [transition_eq ψ hk]
      exact hk ▸ hg i.toPNat k x

@[simp]
theorem lift_mk (g : ℕ+ → R →+* S) (hg : ∀ m k x, g (m * k) (ψ k x) = g m x) (n : ℕ+) (x : R) :
    lift ψ g hg (mk ψ n x) = g n x :=
  DirectLimit.Ring.lift_of ..

@[simp]
theorem lift_of (g : ℕ+ → R →+* S) (hg : ∀ m k x, g (m * k) (ψ k x) = g m x) (x : R) :
    lift ψ g hg (of ψ x) = g 1 x := by
  rw [← mk_one, lift_mk]

/-- Ring maps out of the colimit agree once they agree on every stage. -/
@[ext]
theorem hom_ext {g₁ g₂ : ψ.PNatColimit →+* S} (h : ∀ n, g₁.comp (mk ψ n) = g₂.comp (mk ψ n)) :
    g₁ = g₂ :=
  DirectLimit.Ring.hom_ext _ fun i ↦ h i.toPNat

end Lift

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
    map ψ χ g hg (mk ψ n x) = mk χ n (g x) := by
  rw [map, lift_mk, RingHom.comp_apply]

@[simp]
theorem map_of (g : R →+* S) (hg : ∀ k x, g (ψ k x) = χ k (g x)) (x : R) :
    map ψ χ g hg (of ψ x) = of χ (g x) := by
  rw [← mk_one, map_mk, mk_one]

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

/-! ### The automorphisms induced by `ψ` -/

variable (ψ) in
/-- The ring automorphism of the colimit induced by `ψ k`: it sends `mk ψ n x` to
`mk ψ n (ψ k x)`, and its inverse sends `mk ψ n x` to `mk ψ (n * k) x`. -/
def ringEquiv (k : ℕ+) : ψ.PNatColimit ≃+* ψ.PNatColimit :=
  RingEquiv.ofRingHom (map ψ ψ (ψ k) (apply_apply_comm ψ k))
    (lift ψ (fun n ↦ mk ψ (n * k)) fun m j x ↦ by rw [mul_right_comm, mk_mul_apply])
    (by ext n x; simp)
    (by ext n x; simp)

@[simp]
theorem ringEquiv_mk (k n : ℕ+) (x : R) : ringEquiv ψ k (mk ψ n x) = mk ψ n (ψ k x) := by
  rw [ringEquiv, RingEquiv.ofRingHom_apply, map_mk]

@[simp]
theorem ringEquiv_symm_mk (k n : ℕ+) (x : R) :
    (ringEquiv ψ k).symm (mk ψ n x) = mk ψ (n * k) x := by
  rw [ringEquiv, RingEquiv.ofRingHom_symm_apply, lift_mk]

/-- The map from `R` to its colimit intertwines `ψ k` with the induced automorphism. -/
@[simp]
theorem ringEquiv_of (k : ℕ+) (x : R) : ringEquiv ψ k (of ψ x) = of ψ (ψ k x) :=
  ringEquiv_mk k 1 x

@[simp]
theorem ringEquiv_symm_of (k : ℕ+) (x : R) : (ringEquiv ψ k).symm (of ψ x) = mk ψ k x := by
  rw [← mk_one, ringEquiv_symm_mk, one_mul]

/-- The images of the stages in the colimit increase along divisibility. -/
theorem range_mk_subset (m k : ℕ+) : Set.range (mk ψ m) ⊆ Set.range (mk ψ (m * k)) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨ψ k x, mk_mul_apply m k x⟩

/-- A finite subset of the colimit lies in the image of a single stage. -/
theorem exists_subset_range_mk {t : Set ψ.PNatColimit} (ht : t.Finite) :
    ∃ n, t ⊆ Set.range (mk ψ n) := by
  have hd : Directed (· ⊆ ·) fun n ↦ Set.range (mk ψ n) := fun m n ↦
    ⟨m * n, range_mk_subset m n, mul_comm n m ▸ range_mk_subset n m⟩
  have hs : (ht.toFinset : Set ψ.PNatColimit) ⊆ ⋃ n, Set.range (mk ψ n) := fun z _ ↦ by
    obtain ⟨n, x, rfl⟩ := exists_eq_mk z
    exact Set.mem_iUnion_of_mem n (Set.mem_range_self x)
  simpa using hd.exists_mem_subset_of_finset_subset_biUnion hs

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

/-! ### Faithful flatness -/

section FaithfullyFlat

variable {A : Type*} [CommRing A] {ψ : ℕ+ →* (A →+* A)}

/-- **Faithful flatness of the colimit**: `of ψ` is faithfully flat exactly when every `ψ k` is. -/
theorem faithfullyFlat_of_iff : (of ψ).FaithfullyFlat ↔ ∀ k, (ψ k).FaithfullyFlat := by
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · -- `of ψ ∘ ψ k` is `of ψ` followed by an automorphism of the colimit; cancel `of ψ`.
    have hc : (of ψ).comp (ψ k) = (ringEquiv ψ k : _ →+* _).comp (of ψ) := by ext; simp
    exact .of_comp_of_isPure (hc ▸ h.comp (.of_bijective (ringEquiv ψ k).bijective)) h.isPure
  · -- The colimit is the directed union of its stages, each a copy of `A` over `A` along `ψ n`.
    have hinj (n : ℕ+) : Function.Injective (mk ψ n) := fun x y hxy ↦ by
      obtain ⟨k, hk⟩ := mk_eq_mk_iff.1 hxy
      exact (h k).injective hk
    refine .of_forall_finite_exists_restrict (σA := Subring A) (σB := Subring ψ.PNatColimit)
      fun s _ t ht ↦ ?_
    obtain ⟨n, hn⟩ := exists_subset_range_mk ht
    have hmem (x : A) (_ : x ∈ (⊤ : Subring A)) : of ψ x ∈ (mk ψ n).range :=
      RingHom.mem_range.2 ⟨ψ n x, mk_apply n x⟩
    refine ⟨⊤, (mk ψ n).range, hmem, Set.subset_univ s, by simpa using hn, ?_⟩
    have hc : (of ψ).restrict (⊤ : Subring A) (mk ψ n).range hmem =
        ((mk ψ n).rangeRestrict.comp (ψ n)).comp (⊤ : Subring A).subtype :=
      RingHom.ext fun x ↦ Subtype.ext <| by
        rw [RingHom.coe_restrict_apply, RingHom.comp_apply, RingHom.comp_apply,
          RingHom.coe_rangeRestrict, Subring.subtype_apply, mk_apply]
    have htop : Function.Bijective (⊤ : Subring A).subtype :=
      ⟨Subring.subtype_injective _, RingHom.range_eq_top.1 (Subring.range_subtype _)⟩
    have hrange : Function.Bijective (mk ψ n).rangeRestrict :=
      ⟨fun x y hxy ↦ hinj n <| by
        rw [← RingHom.coe_rangeRestrict, hxy, RingHom.coe_rangeRestrict],
        RingHom.rangeRestrict_surjective _⟩
    rw [hc]
    exact .comp (.of_bijective htop) ((h n).comp (.of_bijective hrange))

end FaithfullyFlat

end PNatColimit

end MonoidHom
