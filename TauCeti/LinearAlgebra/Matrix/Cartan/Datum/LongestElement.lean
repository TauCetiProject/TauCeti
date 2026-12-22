/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.LongestElement
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.Weyl
public import TauCeti.LinearAlgebra.RootSystem.LongestElement
public import TauCeti.LinearAlgebra.RootSystem.Opposition.Basic
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.FundamentalDomain
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.ToralForm.Weyl
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Combinatorics
import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# The longest element of the Weyl group of a Cartan datum of finite type

Let `D` be a Cartan datum of finite type, with weight lattice `X`, coweight lattice `Y` and Weyl
group `W ⊆ GL(Y)` (`TauCeti.CartanDatum.weylGroup`), a Coxeter group on the simple reflections
`sᵢ` that also acts on `X` (`TauCeti.CartanDatum.weightAction`). This file defines the longest
element `w₀` of `W`, carried over from the Weyl group of the root pairing of `D` by
`TauCeti.CartanDatum.IsFiniteType.weylGroupEquiv`, and describes its action on the two lattices.

There is an involution `i ↦ i*` of the index set `ι` with `w₀ αᵢ = -α_{i*}` and
`w₀ hᵢ = -h_{i*}`. It is a symmetry of the Cartan matrix and of the symmetrizer `d`: the first
because `W` preserves the pairing, the second because `W` preserves the toral forms of `D`. So
`-w₀` preserves the cone `Q⁺` of nonnegative combinations of the simple roots and the dominant
weights.

The lattices `X` and `Y` are arbitrary and the Cartan matrix may be decomposable. Finite type is
needed: an infinite Coxeter group has elements of every length, so it has no longest element.

## Main definitions

* `TauCeti.CartanDatum.IsFiniteType.longestElement`: the longest element `w₀`.
* `TauCeti.CartanDatum.IsFiniteType.opposition`: the involution `i ↦ i*`.

## Main results

* `TauCeti.CartanDatum.IsFiniteType.isLongest_longestElement` and
  `TauCeti.CartanDatum.IsFiniteType.length_longestElement`: `w₀` is the longest element, of length
  the number of positive roots. The general theory of `CoxeterSystem.IsLongest` applies to it.
* `TauCeti.CartanDatum.IsFiniteType.weightAction_longestElement_root` and
  `TauCeti.CartanDatum.IsFiniteType.longestElement_coroot`: `w₀ αᵢ = -α_{i*}` and
  `w₀ hᵢ = -h_{i*}`.
* `TauCeti.CartanDatum.IsFiniteType.cartan_opposition` and
  `TauCeti.CartanDatum.IsFiniteType.symmetrizer_opposition`: `a_{i*j*} = aᵢⱼ` and `d_{i*} = dᵢ`.
* `TauCeti.CartanDatum.IsFiniteType.neg_weightAction_longestElement_mem_closure_iff` and
  `TauCeti.CartanDatum.IsFiniteType.isDominant_neg_weightAction_longestElement_iff`: `-w₀`
  preserves `Q⁺` and the dominant weights.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1, no. 6, Corollary 3 of
  Proposition 17 (the longest element and `-w₀`).
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §2.2 (root data and their Weyl groups).
-/

public noncomputable section

open Set RootPairing

namespace TauCeti.CartanDatum.IsFiniteType

variable {ι X Y : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [AddCommGroup Y]
  {D : CartanDatum ι X Y} (hD : D.IsFiniteType)

/-- The simple roots of the base, indexed by `ι`. -/
local notation "σ" => CartanMatrix.Realisation.rootPairingBaseEquiv (toRealisation hD)

/-! ### The longest element -/

/-- **The longest element `w₀`** of the Weyl group of a datum of finite type. -/
def longestElement : D.weylGroup :=
  hD.weylGroupEquiv.symm (TauCeti.longestElement hD.toRootPairing hD.base)

/-- The longest element of the datum is that of its root pairing. -/
@[simp]
theorem weylGroupEquiv_longestElement : hD.weylGroupEquiv hD.longestElement =
    TauCeti.longestElement hD.toRootPairing hD.base :=
  hD.weylGroupEquiv.apply_symm_apply _

/-- `w₀` is the longest element of the Coxeter system of the datum. -/
theorem isLongest_longestElement : D.weylCoxeterSystem.IsLongest hD.longestElement := by
  have h := RootPairing.isLongest_longestElement hD.toRootPairing hD.base
  rw [CoxeterSystem.isLongest_iff] at h ⊢
  intro w
  simpa only [← hD.length_weylGroupEquiv, map_mul, weylGroupEquiv_longestElement] using
    h (hD.weylGroupEquiv w)

/-- **The length of `w₀` is the number of positive roots.** -/
theorem length_longestElement : D.weylCoxeterSystem.length hD.longestElement =
    (posRoots hD.toRootPairing hD.base).ncard := by
  rw [← hD.length_weylGroupEquiv, weylGroupEquiv_longestElement,
    RootPairing.length_weylCoxeterSystem_longestElement]

/-- **The involution `i ↦ i*`** of the index set with `w₀ αᵢ = -α_{i*}`
(`TauCeti.CartanDatum.IsFiniteType.weightAction_longestElement_root`). -/
def opposition : _root_.Equiv.Perm ι :=
  (σ).symm.permCongr (oppositionPerm hD.toRootPairing hD.base)

/-- The involution of `ι` is the opposition involution of the root pairing. -/
theorem baseIdx_opposition (i : ι) : hD.baseIdx (hD.opposition i) =
    TauCeti.opposition hD.toRootPairing hD.base (hD.baseIdx i) := by
  rw [← coe_rootPairingBaseEquiv, ← coe_rootPairingBaseEquiv, opposition,
    _root_.Equiv.permCongr_apply, _root_.Equiv.symm_symm, _root_.Equiv.apply_symm_apply,
    coe_oppositionPerm]

/-- `i ↦ i*` is an involution. -/
@[simp]
theorem opposition_opposition (i : ι) : hD.opposition (hD.opposition i) = i := by
  simp [opposition]

/-- **`w₀ αᵢ = -α_{i*}`.** -/
@[simp]
theorem weightAction_longestElement_root (i : ι) :
    D.weightAction hD.longestElement (D.root i) = -D.root (hD.opposition i) := by
  have h := root_opposition hD.toRootPairing hD.base (hD.baseIdx i)
  rw [← baseIdx_opposition, ← hD.weylGroupEquiv_longestElement, weylGroupEquiv_smul] at h
  rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero]
  simpa using h

/-- `w₀² = 1`. -/
@[simp]
theorem longestElement_mul_self : hD.longestElement * hD.longestElement = 1 :=
  hD.isLongest_longestElement.mul_self

/-- `w₀` acts on `X` as an involution. -/
@[simp]
theorem weightAction_longestElement_longestElement (x : X) :
    D.weightAction hD.longestElement (D.weightAction hD.longestElement x) = x := by
  rw [← mul_apply_eq_comp, ← map_mul, longestElement_mul_self, map_one, one_apply_eq_self]

/-- `⟨w₀ x, hᵢ⟩ = -⟨x, h_{i*}⟩`. -/
@[simp]
theorem coweight_weightAction_longestElement (x : X) (i : ι) :
    D.coweight (D.weightAction hD.longestElement x) i = -D.coweight x (hD.opposition i) := by
  have h := coroot'_opposition hD.toRootPairing hD.base (hD.baseIdx i) x
  rw [← baseIdx_opposition, ← hD.weylGroupEquiv_longestElement, weylGroupEquiv_smul] at h
  simpa [coweight_def, eq_neg_iff_add_eq_zero, add_comm] using h

/-- **`w₀ hᵢ = -h_{i*}`.** -/
@[simp]
theorem longestElement_coroot (i : ι) :
    (hD.longestElement : Y ≃ₗ[ℤ] Y) (D.coroot i) = -D.coroot (hD.opposition i) := by
  refine (LinearMap.IsPerfPair.bijective_right D.pairing).injective (LinearMap.ext fun x ↦ ?_)
  have h := D.pairing_weightAction hD.longestElement (D.weightAction hD.longestElement x)
    (D.coroot i)
  rw [weightAction_longestElement_longestElement] at h
  have h' := hD.coweight_weightAction_longestElement x i
  rw [coweight_def, coweight_def] at h'
  simpa using h.trans h'

/-- **`i ↦ i*` is a symmetry of the Cartan matrix.** -/
@[simp]
theorem cartan_opposition (i j : ι) :
    D.cartan (hD.opposition i) (hD.opposition j) = D.cartan i j := by
  have h := D.pairing_weightAction hD.longestElement (D.root j) (D.coroot i)
  simpa only [weightAction_longestElement_root, longestElement_coroot, map_neg,
    LinearMap.neg_apply, neg_neg, pairing_root_coroot] using h

/-- **`i ↦ i*` preserves the symmetrizer**: `d_{i*} = dᵢ`. -/
@[simp]
theorem symmetrizer_opposition (i : ι) : D.symmetrizer (hD.opposition i) = D.symmetrizer i := by
  obtain ⟨T⟩ := D.instNonemptyToralForm
  have h := T.form_weylGroup hD.longestElement (D.coroot i) (D.coroot i)
  simp only [longestElement_coroot, map_neg, LinearMap.neg_apply, neg_neg] at h
  have h1 := (T.symmetrizer_mul_form_coroot_self (hD.opposition i)).trans
    (T.symmetrizer_mul_form_coroot_self i).symm
  rw [h] at h1
  exact_mod_cast mul_right_cancel₀ (T.form_coroot_self_ne_zero i) h1

/-! ### Dominant weights and the positive cone -/

/-- **`-w₀` preserves the dominant weights.** -/
@[simp]
theorem isDominant_neg_weightAction_longestElement_iff {lam : X} :
    D.IsDominant (-D.weightAction hD.longestElement lam) ↔ D.IsDominant lam := by
  have := hD.toRootPairing.flip_isReduced
  have h {x : X} (hx : D.IsDominant x) : D.IsDominant (-D.weightAction hD.longestElement x) := by
    rw [hD.isDominant_iff_mem_dominantChamber] at hx ⊢
    rw [← hD.weylGroupEquiv_smul, weylGroupEquiv_longestElement]
    exact neg_smul_mem_dominantChamber_longestElement hx
  exact ⟨fun hx ↦ by simpa using h hx, h⟩

/-- **`-w₀` preserves `Q⁺`**, the submonoid of `X` generated by the simple roots. -/
@[simp]
theorem neg_weightAction_longestElement_mem_closure_iff {x : X} :
    -D.weightAction hD.longestElement x ∈ AddSubmonoid.closure (range D.root) ↔
      x ∈ AddSubmonoid.closure (range D.root) := by
  have hcone : AddSubmonoid.closure (range D.root) = posRootCone hD.toRootPairing hD.base := by
    rw [posRootCone_def]
    congr 1
    ext y
    simp [hD.mem_support_base_iff]
  rw [hcone, ← hD.weylGroupEquiv_smul, weylGroupEquiv_longestElement,
    neg_smul_mem_posRootCone_longestElement_iff]

end TauCeti.CartanDatum.IsFiniteType
