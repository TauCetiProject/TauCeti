/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Knot.CurveHomology
public import TauCeti.LowDimTopology.Heegaard.Knot.Infinity
public import TauCeti.LowDimTopology.Heegaard.Summand

/-!
# The summands of the infinity knot complex indexed by relative `ε`-classes

Let `(Σ, α, β, w, z)` be a doubly pointed Heegaard diagram of a knot `K` in a closed `3`-manifold
`Y`. Ozsváth and Szabó attach to each generator `x` a relative spin^c structure
`s_{w,z}(x) ∈ Spin^c(Y, K)`, an affine space over `H²(Y, K) ≅ H₁(Y ∖ K)`, and show that for a
Whitney disk `φ` from `x` to `y`

`s_{w,z}(x) - s_{w,z}(y) = (n_z(φ) - n_w(φ)) PD[μ]`

(*Holomorphic disks and knot invariants*, Lemma 2.5), where `μ` is the meridian of `K`. The
differential of the knot complex sends the cell `[x, i, j]` to cells `[y, i - n_w(φ), j - n_z(φ)]`,
so it preserves the relative spin^c structure `s_{w,z}(x) + (i - j) PD[μ]` of a cell, and the
infinity knot complex splits as the direct sum of the subcomplexes spanned by the cells of one
relative spin^c structure (§2.3 of the same paper).

This file develops that splitting for the incidence data `TauCeti.HeegaardRegionSystem`, with the
class `ε(x, y)` of the knot complement (`TauCeti.HeegaardRegionSystem.knotEpsilon`) in place of the
difference of relative spin^c structures. A pair `(x, k)` of a generator and an integer stands for
`s_{w,z}(x) - k PD[μ]`, so that the cell `[x, i, j]` corresponds to the pair `(x, j - i)`. Two pairs
are related when `ε(x, y) = (k - l) μ` (`knotEpsilonSetoid`), and the classes are the
**relative `ε`-classes** `TauCeti.HeegaardRegionSystem.KnotEpsilonClass w z`. When `w` and `z` lie
in different regions, two pairs lie in the same class exactly when some domain `D` from `x` to `y`
has `n_z(D) - n_w(D) = k - l`
(`TauCeti.HeegaardRegionSystem.knotEpsilonClass_eq_knotEpsilonClass_iff_exists_isDomainBetween`).
On an actual diagram the relative `ε`-classes are the relative spin^c structures represented by
pairs; as for `TauCeti.HeegaardRegionSystem.EpsilonClass`, they are not a definition of the
relative spin^c structures, and their identification is geometric and not formalized here.

Forgetting the knot, the class of `(x, k)` maps to the `ε`-class of `x`
(`TauCeti.HeegaardRegionSystem.KnotEpsilonClass.toEpsilonClass`), the counterpart of the filling
map `Spin^c(Y, K) → Spin^c(Y)`. Its fibre over the `ε`-class of `y` consists of the classes of the
pairs `(y, l)` (`TauCeti.HeegaardRegionSystem.KnotEpsilonClass.toEpsilonClass_eq_epsilonClass_iff`),
and, when `w` and `z` lie in different regions, two of these agree exactly when `l - l'` is a
periodic Alexander value
(`TauCeti.HeegaardRegionSystem.knotEpsilonClass_eq_knotEpsilonClass_right_iff`): the fibre is a
quotient of `ℤ` by the order of the meridian.

The chains of the full infinity knot complex supported on the cells of one class `c` form the
summand `TauCeti.HeegaardRegionSystem.knotInfinityEpsilonSummand w z c`, and the chains are the
internal direct sum of the summands
(`TauCeti.HeegaardRegionSystem.isInternal_knotInfinityEpsilonSummand`). The infinity knot
differential maps each summand to itself and commutes with the projection onto it
(`TauCeti.HeegaardRegionSystem.knotInfinityDifferential_filter`). The action of `U`, the shift by
`(1, 1)`, also preserves each summand
(`TauCeti.HeegaardRegionSystem.knotInfinityShift_mem_knotInfinityEpsilonSummand_iff`).
Forgetting the second index maps the summand of `c` into the summand of the `ε`-class of `c` in
`CF^∞` of the ambient manifold
(`TauCeti.HeegaardRegionSystem.knotInfinityForget_mem_epsilonSummand`). For an Alexander grading
`A` the class of `(x, A(x))` only depends on the `ε`-class of `x`, and when `w` and `z` lie in
different regions, `CFK^∞` for `A` is the sum of the summands of these classes
(`TauCeti.HeegaardRegionSystem.knotInfinityAlexanderSubmodule_eq_iSup_knotInfinityEpsilonSummand`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.KnotEpsilonClass`: the classes of pairs `(x, k)` under
  `ε(x, y) = (k - l) μ`.
* `TauCeti.HeegaardRegionSystem.knotEpsilonClass`: the class of a pair.
* `TauCeti.HeegaardRegionSystem.KnotEpsilonClass.lift`: a function on pairs that is constant on
  relative `ε`-classes, descended to the classes.
* `TauCeti.HeegaardRegionSystem.KnotEpsilonClass.toEpsilonClass`: the `ε`-class of the
  generator of a pair.
* `TauCeti.HeegaardRegionSystem.knotInfinityEpsilonSummand`: the chains of the full infinity knot
  complex supported on the cells of one class.

## Main results

* `TauCeti.HeegaardRegionSystem.knotEpsilonClass_eq_knotEpsilonClass_iff_exists_isDomainBetween`:
  two pairs lie in the same class exactly when a domain joins them with the right multiplicities.
* `TauCeti.HeegaardRegionSystem.KnotEpsilonClass.toEpsilonClass_eq_epsilonClass_iff` and
  `TauCeti.HeegaardRegionSystem.knotEpsilonClass_eq_knotEpsilonClass_right_iff`: the fibres of the
  map to `ε`-classes.
* `TauCeti.HeegaardRegionSystem.isInternal_knotInfinityEpsilonSummand`: the chains of the full
  infinity knot complex are the internal direct sum of the summands.
* `TauCeti.HeegaardRegionSystem.knotInfinityEpsilonSummand_le_comap_knotInfinityDifferential` and
  `TauCeti.HeegaardRegionSystem.knotInfinityDifferential_filter`: the infinity knot differential
  preserves the summands and commutes with the projections onto them.
* `TauCeti.HeegaardRegionSystem.knotInfinityAlexanderSubmodule_eq_iSup_knotInfinityEpsilonSummand`:
  `CFK^∞` for an Alexander grading is a sum of summands.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and knot invariants*, Adv. Math. **186** (2004),
  [arXiv:math/0209056](https://arxiv.org/abs/math/0209056), §2.3: relative spin^c structures of
  a doubly pointed diagram, Lemma 2.5 and the splitting of `CFK^∞` along them.
-/

public section

open LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

section KnotEpsilonClass

variable (w z : Basepoint)

/-- The relation `ε(x, y) = (k - l) μ` on pairs `(x, k)` of a generator and an integer, in the
knot complement of a doubly pointed diagram. It is an equivalence relation since `ε` vanishes on
the diagonal and is additive along chains of generators. -/
def knotEpsilonSetoid : Setoid (H.Generator × ℤ) where
  r p q := H.knotEpsilon w z p.1 q.1 = (p.2 - q.2) • H.knotMeridian w z
  iseqv :=
    { refl := fun p => by rw [knotEpsilon_self, sub_self, zero_smul]
      symm := fun {p q} h => by rw [← neg_knotEpsilon, h, ← neg_smul, neg_sub]
      trans := fun {p q r} h₁ h₂ => by
        rw [← knotEpsilon_add_knotEpsilon p.1 q.1 r.1, h₁, h₂, ← add_smul, sub_add_sub_cancel] }

/-- The **relative `ε`-classes** of a doubly pointed diagram: the classes of pairs `(x, k)` under
`ε(x, y) = (k - l) μ`. On an actual diagram the class of `(x, k)` corresponds to the relative
spin^c structure `s_{w,z}(x) - k PD[μ]`, and the cell `[x, i, j]` of the infinity knot complex has
the class of `(x, j - i)`. -/
def KnotEpsilonClass : Type u :=
  Quotient (H.knotEpsilonSetoid w z)

/-- The relative `ε`-class of the pair `(x, k)`. -/
def knotEpsilonClass (x : H.Generator) (k : ℤ) : H.KnotEpsilonClass w z :=
  Quotient.mk (H.knotEpsilonSetoid w z) (x, k)

variable {H w z} {x y : H.Generator} {k l : ℤ}

/-- The relation of `knotEpsilonSetoid` is `ε(x, y) = (k - l) μ`. -/
theorem knotEpsilonSetoid_apply {p q : H.Generator × ℤ} :
    H.knotEpsilonSetoid w z p q ↔ H.knotEpsilon w z p.1 q.1 = (p.2 - q.2) • H.knotMeridian w z :=
  Iff.rfl

/-- Two pairs lie in the same relative `ε`-class exactly when `ε(x, y) = (k - l) μ`. -/
theorem knotEpsilonClass_eq_knotEpsilonClass_iff :
    H.knotEpsilonClass w z x k = H.knotEpsilonClass w z y l ↔
      H.knotEpsilon w z x y = (k - l) • H.knotMeridian w z :=
  Quotient.eq

variable (H w z) in
/-- Every relative `ε`-class is the class of a pair. -/
theorem knotEpsilonClass_surjective :
    Function.Surjective fun p : H.Generator × ℤ => H.knotEpsilonClass w z p.1 p.2 :=
  Quotient.mk_surjective

/-- Induction on relative `ε`-classes: a property of all classes of pairs holds for all classes. -/
@[elab_as_elim]
theorem KnotEpsilonClass.ind {motive : H.KnotEpsilonClass w z → Prop}
    (h : ∀ x k, motive (H.knotEpsilonClass w z x k)) (c : H.KnotEpsilonClass w z) : motive c :=
  Quotient.ind (fun p => h p.1 p.2) c

/-- A function on pairs that is constant on relative `ε`-classes descends to the classes. -/
def KnotEpsilonClass.lift {β : Sort*} (f : H.Generator → ℤ → β)
    (hf : ∀ x k y l, H.knotEpsilonClass w z x k = H.knotEpsilonClass w z y l → f x k = f y l) :
    H.KnotEpsilonClass w z → β :=
  Quotient.lift (fun p => f p.1 p.2) fun p q h => hf p.1 p.2 q.1 q.2 (Quotient.sound h)

/-- The descended function takes the value `f x k` on the class of `(x, k)`. -/
@[simp]
theorem KnotEpsilonClass.lift_knotEpsilonClass {β : Sort*} (f : H.Generator → ℤ → β)
    (hf : ∀ x k y l, H.knotEpsilonClass w z x k = H.knotEpsilonClass w z y l → f x k = f y l)
    (x : H.Generator) (k : ℤ) :
    KnotEpsilonClass.lift f hf (H.knotEpsilonClass w z x k) = f x k :=
  (rfl)

/-- **Relative `ε`-classes along a domain.** If `D` is a domain from `x` to `y`, the pair `(x, k)`
has the class of `(y, k - (n_z(D) - n_w(D)))`. This is the class of the cells
`[y, i - n_w(D), j - n_z(D)]` reached from `[x, i, j]` by the knot differential. -/
theorem IsDomainBetween.knotEpsilonClass_eq {D : Region → ℤ} (hD : H.IsDomainBetween x y D)
    (k : ℤ) :
    H.knotEpsilonClass w z x k =
      H.knotEpsilonClass w z y (k - (D (H.basepoint z) - D (H.basepoint w))) := by
  rw [knotEpsilonClass_eq_knotEpsilonClass_iff, sub_sub_cancel, hD.knotEpsilon_eq]

/-- **Relative `ε`-classes and domains.** When `w` and `z` lie in different regions, the pairs
`(x, k)` and `(y, l)` lie in the same class exactly when some domain `D` from `x` to `y` has
`n_z(D) - n_w(D) = k - l`. -/
theorem knotEpsilonClass_eq_knotEpsilonClass_iff_exists_isDomainBetween
    (hwz : H.basepoint w ≠ H.basepoint z) :
    H.knotEpsilonClass w z x k = H.knotEpsilonClass w z y l ↔
      ∃ D, H.IsDomainBetween x y D ∧ D (H.basepoint z) - D (H.basepoint w) = k - l := by
  classical
  refine ⟨fun h => ?_, fun ⟨D, hD, hk⟩ => by
    rw [knotEpsilonClass_eq_knotEpsilonClass_iff, hD.knotEpsilon_eq, hk]⟩
  -- `(k - l) μ` is the class of the boundary of `D₀ = (k - l) R_z`, so a connecting chain from
  -- `x` to `y` differs from `∂ D₀` by the boundary of a domain `E` vanishing at `w` and `z`.
  obtain ⟨c, hc⟩ := H.exists_isConnectingChain x y
  have hD₀ := KnotCurveHomology.mk_domainBoundary (H := H) (w := w) (z := z)
    (Pi.single (H.basepoint z) (k - l))
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hwz, sub_zero] at hD₀
  rw [knotEpsilonClass_eq_knotEpsilonClass_iff, hc.knotEpsilon_eq, ← hD₀,
    KnotCurveHomology.mk_eq_mk_iff, mem_knotArcRelations_iff] at h
  obtain ⟨E, hw, hz, hE⟩ := h
  refine ⟨Pi.single (H.basepoint z) (k - l) + E,
    hc.isDomainBetween_of_sub_mem_curveCycles ?_, ?_⟩
  · simpa [map_add, sub_sub] using hE
  · simp [Pi.single_eq_of_ne hwz, hw, hz]

/-- When `w` and `z` lie in different regions, the pairs `(x, k)` and `(x, l)` of one generator lie
in the same class exactly when `k - l` is a periodic Alexander value. -/
theorem knotEpsilonClass_eq_knotEpsilonClass_right_iff (hwz : H.basepoint w ≠ H.basepoint z) :
    H.knotEpsilonClass w z x k = H.knotEpsilonClass w z x l ↔
      k - l ∈ H.periodicAlexanderValues w z := by
  rw [knotEpsilonClass_eq_knotEpsilonClass_iff, knotEpsilon_self, eq_comm,
    zsmul_knotMeridian_eq_zero_iff hwz]

/-- When `w` and `z` lie in different regions and the periodic Alexander values vanish, distinct
integers give distinct classes of pairs with the same generator. -/
theorem knotEpsilonClass_right_injective (hwz : H.basepoint w ≠ H.basepoint z)
    (hA : H.periodicAlexanderValues w z = ⊥) (x : H.Generator) :
    Function.Injective (H.knotEpsilonClass w z x) := fun k l h => by
  rwa [knotEpsilonClass_eq_knotEpsilonClass_right_iff hwz, hA, AddSubgroup.mem_bot,
    sub_eq_zero] at h

section ToEpsilonClass

variable (H w z) in
/-- The `ε`-class of the closed diagram underlying a relative `ε`-class: the class of `(x, k)` is
sent to the `ε`-class of `x`. On an actual diagram this is the map `Spin^c(Y, K) → Spin^c(Y)`. -/
def KnotEpsilonClass.toEpsilonClass : H.KnotEpsilonClass w z → H.EpsilonClass :=
  KnotEpsilonClass.lift (fun x _ => H.epsilonClass x) fun _ _ _ _ h =>
    epsilonClass_eq_epsilonClass_iff.mpr <| by
      simpa using congrArg (KnotCurveHomology.toCurveHomology H w z)
        (knotEpsilonClass_eq_knotEpsilonClass_iff.mp h)

/-- The class of `(x, k)` is sent to the `ε`-class of `x`. -/
@[simp]
theorem KnotEpsilonClass.toEpsilonClass_knotEpsilonClass (x : H.Generator) (k : ℤ) :
    KnotEpsilonClass.toEpsilonClass H w z (H.knotEpsilonClass w z x k) = H.epsilonClass x :=
  (rfl)

/-- **The fibres of the map to `ε`-classes.** A relative `ε`-class lies over the `ε`-class of `y`
exactly when it is the class of a pair `(y, l)`. -/
theorem KnotEpsilonClass.toEpsilonClass_eq_epsilonClass_iff {c : H.KnotEpsilonClass w z} :
    KnotEpsilonClass.toEpsilonClass H w z c = H.epsilonClass y ↔
      ∃ l, c = H.knotEpsilonClass w z y l := by
  induction c using KnotEpsilonClass.ind with
  | h x k =>
    refine ⟨fun h => ?_, fun ⟨l, hl⟩ => by rw [hl, toEpsilonClass_knotEpsilonClass]⟩
    rw [toEpsilonClass_knotEpsilonClass, epsilonClass_eq_epsilonClass_iff,
      ← KnotCurveHomology.toCurveHomology_knotEpsilon (w := w) (z := z), ← AddMonoidHom.mem_ker,
      KnotCurveHomology.ker_toCurveHomology, AddSubgroup.mem_zmultiples_iff] at h
    obtain ⟨m, hm⟩ := h
    exact ⟨k - m, knotEpsilonClass_eq_knotEpsilonClass_iff.mpr (by rw [sub_sub_cancel, hm])⟩

variable (H w z) in
/-- Every `ε`-class lies under a relative `ε`-class. -/
theorem KnotEpsilonClass.toEpsilonClass_surjective :
    Function.Surjective (KnotEpsilonClass.toEpsilonClass H w z) := fun c =>
  EpsilonClass.ind (motive := fun c => ∃ d, KnotEpsilonClass.toEpsilonClass H w z d = c)
    (fun x => ⟨H.knotEpsilonClass w z x 0, rfl⟩) c

end ToEpsilonClass

/-- **An Alexander grading picks one relative `ε`-class over each `ε`-class.** For an Alexander
grading `A` of the generators, with `A(x) - A(y) = n_z(D) - n_w(D)` for every domain `D` from `x`
to `y`, the class of `(x, A(x))` only depends on the `ε`-class of `x`. -/
theorem knotEpsilonClass_eq_of_epsilonClass_eq {A : H.Generator → ℤ}
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      A x - A y = D (H.basepoint z) - D (H.basepoint w))
    (h : H.epsilonClass x = H.epsilonClass y) :
    H.knotEpsilonClass w z x (A x) = H.knotEpsilonClass w z y (A y) := by
  obtain ⟨D, hD⟩ := epsilonClass_eq_epsilonClass_iff_exists_isDomainBetween.mp h
  rw [hD.knotEpsilonClass_eq, ← hA hD, sub_sub_cancel]

end KnotEpsilonClass

section Summand

variable (w z : Basepoint)

/-- The summand of the full infinity knot complex of the relative `ε`-class `c`: the chains
supported on the cells `[x, i, j]` such that `(x, j - i)` has class `c`. -/
def knotInfinityEpsilonSummand (c : H.KnotEpsilonClass w z) :
    Submodule (ZMod 2) (H.Generator × ℤ × ℤ →₀ ZMod 2) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {g | H.knotEpsilonClass w z g.1 (g.2.2 - g.2.1) = c}

variable {H w z}

/-- The summand of `c` is the submodule of chains supported on the cells `[x, i, j]` such that
`(x, j - i)` has class `c`. -/
theorem knotInfinityEpsilonSummand_eq_supported (c : H.KnotEpsilonClass w z) :
    H.knotInfinityEpsilonSummand w z c =
      Finsupp.supported (ZMod 2) (ZMod 2) {g | H.knotEpsilonClass w z g.1 (g.2.2 - g.2.1) = c} :=
  (rfl)

/-- A chain lies in the summand of `c` exactly when every cell `[x, i, j]` of its support has
`(x, j - i)` of class `c`. -/
theorem mem_knotInfinityEpsilonSummand_iff {c : H.KnotEpsilonClass w z}
    {v : H.Generator × ℤ × ℤ →₀ ZMod 2} :
    v ∈ H.knotInfinityEpsilonSummand w z c ↔
      ∀ g ∈ v.support, H.knotEpsilonClass w z g.1 (g.2.2 - g.2.1) = c := by
  rw [knotInfinityEpsilonSummand_eq_supported, Finsupp.mem_supported, Set.subset_def]
  simp only [Finset.mem_coe, Set.mem_ofPred_eq]

/-- A cell `[x, i, j]` lies in the summand of the class of `(x, j - i)`. -/
theorem single_mem_knotInfinityEpsilonSummand (x : H.Generator) (i j : ℤ) (a : ZMod 2) :
    Finsupp.single (x, i, j) a ∈
      H.knotInfinityEpsilonSummand w z (H.knotEpsilonClass w z x (j - i)) :=
  Finsupp.single_mem_supported (ZMod 2) a rfl

variable (H w z)

/-- The summands of distinct relative `ε`-classes are independent. -/
theorem iSupIndep_knotInfinityEpsilonSummand : iSupIndep (H.knotInfinityEpsilonSummand w z) :=
  Finsupp.iSupIndep_supported_setOf_eq (ZMod 2)
    fun g : H.Generator × ℤ × ℤ => H.knotEpsilonClass w z g.1 (g.2.2 - g.2.1)

/-- The summands span the chains of the full infinity knot complex. -/
theorem iSup_knotInfinityEpsilonSummand : ⨆ c, H.knotInfinityEpsilonSummand w z c = ⊤ :=
  Finsupp.iSup_supported_setOf_eq (ZMod 2)
    fun g : H.Generator × ℤ × ℤ => H.knotEpsilonClass w z g.1 (g.2.2 - g.2.1)

/-- **The splitting of the infinity knot complex along relative `ε`-classes.** The chains of the
full infinity knot complex are the internal direct sum of the summands of the relative
`ε`-classes. -/
theorem isInternal_knotInfinityEpsilonSummand [DecidableEq (H.KnotEpsilonClass w z)] :
    DirectSum.IsInternal (H.knotInfinityEpsilonSummand w z) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (H.iSupIndep_knotInfinityEpsilonSummand w z) (H.iSup_knotInfinityEpsilonSummand w z)

variable {H w z}

/-- The shifts by `(a, a)`, in particular the action of `U`, preserve and reflect the summand of
each relative `ε`-class. -/
@[simp]
theorem knotInfinityShift_mem_knotInfinityEpsilonSummand_iff {c : H.KnotEpsilonClass w z} (a : ℤ)
    {v : H.Generator × ℤ × ℤ →₀ ZMod 2} :
    H.knotInfinityShift a a v ∈ H.knotInfinityEpsilonSummand w z c ↔
      v ∈ H.knotInfinityEpsilonSummand w z c := by
  have hs : (fun g : H.Generator × ℤ × ℤ => (g.1, g.2.1 - a, g.2.2 - a)) ⁻¹'
      {g | H.knotEpsilonClass w z g.1 (g.2.2 - g.2.1) = c} =
      {g | H.knotEpsilonClass w z g.1 (g.2.2 - g.2.1) = c} :=
    Set.ext fun g => by simp
  rw [knotInfinityEpsilonSummand_eq_supported, knotInfinityShift_mem_supported_iff, hs]

/-- Forgetting the second index maps the summand of a relative `ε`-class into the summand of the
underlying `ε`-class in the chains of `CF^∞`, the chains with Laurent coefficients. -/
theorem knotInfinityForget_mem_epsilonSummand {c : H.KnotEpsilonClass w z}
    {v : H.Generator × ℤ × ℤ →₀ ZMod 2} (hv : v ∈ H.knotInfinityEpsilonSummand w z c) :
    H.knotInfinityForget v ∈
      H.epsilonSummand (ZMod 2)[T;T⁻¹] (KnotEpsilonClass.toEpsilonClass H w z c) := by
  rw [epsilonSummand_eq_supported, Finsupp.mem_supported]
  refine (Finsupp.mem_supported (ZMod 2) _).1 <| Finsupp.map_mem_supported_of_forall_single_mem
    (ZMod 2) H.knotInfinityForget (fun g hg a => ?_) hv
  obtain ⟨x, i, j⟩ := g
  rw [Set.mem_ofPred_eq] at hg
  rw [knotInfinityForget_single, Finsupp.smul_single, ← hg,
    KnotEpsilonClass.toEpsilonClass_knotEpsilonClass]
  exact Finsupp.single_mem_supported (ZMod 2) _ rfl

section Differential

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {χ : Region → ℤ}

/-- The cells in the support of the infinity knot differential of a cell `[x, i, j]` have the class
of `(x, j - i)`. -/
theorem knotEpsilonClass_eq_of_mem_support_knotInfinityDifferential_single {x : H.Generator}
    {i j : ℤ} {a : ZMod 2} {g : H.Generator × ℤ × ℤ}
    (hg : g ∈ (H.knotInfinityDifferential χ w z (Finsupp.single (x, i, j) a)).support) :
    H.knotEpsilonClass w z g.1 (g.2.2 - g.2.1) = H.knotEpsilonClass w z x (j - i) := by
  rw [knotInfinityDifferential_single] at hg
  obtain ⟨m, hm, hgm⟩ := exists_coeff_ne_zero_of_mem_support_knotInfinityLift
    (Finsupp.support_smul hg)
  obtain ⟨y, i', j'⟩ := g
  simp only [Prod.mk.injEq] at hgm
  dsimp only
  rw [knotDifferential_single_apply, one_mul] at hm
  obtain ⟨D, hD, hw, hz⟩ := exists_mem_minusDomains_of_coeff_knotCoefficient_ne_zero hm
  rw [(mem_minusDomains_iff.mp hD).1.knotEpsilonClass_eq (j - i), hw, hz]
  congr 1
  omega

/-- The nonzero coefficients of the infinity knot differential join cells of the same relative
`ε`-class. -/
private theorem knotEpsilonClass_eq_of_knotInfinityLift_ne_zero {g g' : H.Generator × ℤ × ℤ}
    (h : H.knotInfinityLift g.2.1 g.2.2 (H.knotDifferential χ w z (Finsupp.single g.1 1)) g' ≠ 0) :
    H.knotEpsilonClass w z g'.1 (g'.2.2 - g'.2.1) = H.knotEpsilonClass w z g.1 (g.2.2 - g.2.1) :=
  knotEpsilonClass_eq_of_mem_support_knotInfinityDifferential_single (a := 1)
    (Finsupp.mem_support_iff.mpr (by rwa [knotInfinityDifferential_single, one_smul]))

/-- **The infinity knot differential preserves the relative `ε`-classes.** It maps the summand of
each relative `ε`-class to itself. -/
theorem knotInfinityEpsilonSummand_le_comap_knotInfinityDifferential (c : H.KnotEpsilonClass w z) :
    H.knotInfinityEpsilonSummand w z c ≤
      (H.knotInfinityEpsilonSummand w z c).comap (H.knotInfinityDifferential χ w z) := fun _ =>
  Finsupp.mem_supported_of_apply_eq_sum knotInfinityDifferential_apply
    (fun _ hg _ h => (knotEpsilonClass_eq_of_knotInfinityLift_ne_zero h).trans hg)

/-- **The splitting of the infinity knot complex along relative `ε`-classes.** The infinity knot
differential commutes with the projection of a chain onto the summand of each relative
`ε`-class. -/
theorem knotInfinityDifferential_filter [DecidableEq (H.KnotEpsilonClass w z)]
    (c : H.KnotEpsilonClass w z) (v : H.Generator × ℤ × ℤ →₀ ZMod 2) :
    H.knotInfinityDifferential χ w z
        (v.filter fun g => H.knotEpsilonClass w z g.1 (g.2.2 - g.2.1) = c) =
      (H.knotInfinityDifferential χ w z v).filter
        fun g => H.knotEpsilonClass w z g.1 (g.2.2 - g.2.1) = c :=
  Finsupp.filter_of_apply_eq_sum knotInfinityDifferential_apply
    (fun _ _ h => by rw [knotEpsilonClass_eq_of_knotInfinityLift_ne_zero h]) v

end Differential

/-- **`CFK^∞` is a sum of relative `ε`-summands.** Let `A` be an Alexander grading of the
generators, with `A(x) - A(y) = n_z(D) - n_w(D)` for every domain `D` from `x` to `y`. When `w`
and `z` lie in different regions, the chains of `CFK^∞` for `A`, supported on the cells
`[x, i, j]` with `j - i = A(x)`, are the sum of the summands of the classes of the pairs
`(x, A(x))`, one for each `ε`-class. -/
theorem knotInfinityAlexanderSubmodule_eq_iSup_knotInfinityEpsilonSummand
    (hwz : H.basepoint w ≠ H.basepoint z) {A : H.Generator → ℤ}
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      A x - A y = D (H.basepoint z) - D (H.basepoint w)) :
    H.knotInfinityAlexanderSubmodule A =
      ⨆ x, H.knotInfinityEpsilonSummand w z (H.knotEpsilonClass w z x (A x)) := by
  have hS : ⨆ x, H.knotInfinityEpsilonSummand w z (H.knotEpsilonClass w z x (A x)) =
      Finsupp.supported (ZMod 2) (ZMod 2) (⋃ x, {g : H.Generator × ℤ × ℤ |
        H.knotEpsilonClass w z g.1 (g.2.2 - g.2.1) = H.knotEpsilonClass w z x (A x)}) :=
    (Finsupp.supported_iUnion _).symm
  -- A cell `[y, i, j]` has `j - i = A(y)` exactly when `(y, j - i)` has the class of some
  -- `(x, A(x))`.
  have key (g : H.Generator × ℤ × ℤ) : g.2.2 - g.2.1 = A g.1 ↔ ∃ x,
      H.knotEpsilonClass w z g.1 (g.2.2 - g.2.1) = H.knotEpsilonClass w z x (A x) := by
    refine ⟨fun h => ⟨g.1, by rw [h]⟩, fun ⟨x, hx⟩ => ?_⟩
    have hε := congrArg (KnotEpsilonClass.toEpsilonClass H w z) hx
    simp only [KnotEpsilonClass.toEpsilonClass_knotEpsilonClass] at hε
    rw [← knotEpsilonClass_eq_of_epsilonClass_eq hA hε,
      knotEpsilonClass_eq_knotEpsilonClass_right_iff hwz,
      mem_periodicAlexanderValues_iff_exists_isDomainBetween g.1] at hx
    -- A periodic Alexander value is `A(y) - A(y) = 0`.
    obtain ⟨E, hE, hk⟩ := hx
    rw [← sub_eq_zero, ← hk, ← hA hE, sub_self]
  ext v
  rw [hS, mem_knotInfinityAlexanderSubmodule_iff, Finsupp.mem_supported]
  simp only [Set.subset_def, Finset.mem_coe, Set.mem_iUnion, Set.mem_ofPred_eq, key]

end Summand

end HeegaardRegionSystem

end TauCeti
