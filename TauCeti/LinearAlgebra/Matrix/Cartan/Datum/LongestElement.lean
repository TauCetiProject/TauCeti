/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.LongestElement
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.ToralForm
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.LongestElement
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Combinatorics
import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain
import TauCeti.LinearAlgebra.RootSystem.Opposition.Basic
import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# The longest element of the Weyl group of a Cartan datum of finite type

Let `D` be a Cartan datum of finite type, with weight lattice `X`, coweight lattice `Y` and Weyl
group `W ⊆ GL(Y)` (`TauCeti.CartanDatum.weylGroup`), a Coxeter group on the simple reflections
`sᵢ` that also acts on `X` (`TauCeti.CartanDatum.weightAction`). This file identifies `W` with the
Weyl group of the root pairing of `D` (`TauCeti.CartanDatum.IsFiniteType.toRootPairing`), and
carries over the longest element `w₀` and its action on the two lattices.

There is an involution `i ↦ i*` of the index set `ι` with `w₀ αᵢ = -α_{i*}` and
`w₀ hᵢ = -h_{i*}`. It is a symmetry of the Cartan matrix and of the symmetrizer `d`: the first
because `W` preserves the pairing, the second because `W` preserves the toral forms of `D`. So
`-w₀` preserves the cone `Q⁺` of nonnegative combinations of the simple roots and the dominant
weights.

The lattices `X` and `Y` are arbitrary and the Cartan matrix may be decomposable. Finite type is
needed: an infinite Coxeter group has elements of every length, so it has no longest element.

## Main definitions

* `TauCeti.CartanDatum.IsFiniteType.weylGroupEquiv`: the Weyl group of the datum is that of its
  root pairing, compatibly with the actions on `X`.
* `TauCeti.CartanDatum.IsFiniteType.longestElement`: the longest element `w₀`.
* `TauCeti.CartanDatum.IsFiniteType.opposition`: the involution `i ↦ i*`.

## Main results

* `TauCeti.CartanDatum.IsFiniteType.length_weylGroupEquiv`: the identification of the two Weyl
  groups preserves the length.
* `TauCeti.CartanDatum.IsFiniteType.length_eq_ncard_inversions`: the length of `w` is the number of
  positive roots that `w` makes negative.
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
* `TauCeti.CartanDatum.IsFiniteType.existsUnique_isDominant_weightAction`: every `W`-orbit in `X`
  contains exactly one dominant weight.
* `TauCeti.CartanDatum.ToralForm.form_weylGroup`: the Weyl group of any Cartan datum preserves its
  toral forms.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1, no. 6, Corollary 3 of
  Proposition 17 (the longest element and `-w₀`).
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §2.2 (root data and their Weyl groups).
-/

public noncomputable section

open Set RootPairing

namespace TauCeti.CartanDatum.ToralForm

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  (T : D.ToralForm)

/-- A simple reflection `sᵢ` of the coweight lattice preserves every toral form. -/
@[simp]
theorem form_coreflection (i : ι) (y z : Y) :
    T.form (D.coreflection i y) (D.coreflection i z) = T.form y z := by
  have hd : (D.symmetrizer i : ℤ) ≠ 0 := by exact_mod_cast (D.symmetrizer_pos i).ne'
  have hl (z : Y) : (D.symmetrizer i : ℤ) * T.form (D.coroot i) z =
      T.scale * D.pairing (D.root i) z := by
    simpa [simpleTorus_def] using T.form_simpleTorus i z
  have hr (y : Y) : T.form y (D.coroot i) = T.form (D.coroot i) y := T.isSymm.eq _ _
  have hs := hl (D.coroot i)
  rw [D.pairing_root_coroot_self] at hs
  refine mul_left_cancel₀ hd ?_
  simp only [coreflection_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hr y]
  linear_combination (-D.pairing (D.root i) y) * hl z - D.pairing (D.root i) z * hl y +
    D.pairing (D.root i) y * D.pairing (D.root i) z * hs

/-- **The Weyl group preserves every toral form.** -/
@[simp]
theorem form_weylGroup (w : D.weylGroup) (y z : Y) :
    T.form ((w : Y ≃ₗ[ℤ] Y) y) ((w : Y ≃ₗ[ℤ] Y) z) = T.form y z := by
  classical
  induction w using D.weylCoxeterSystem.simple_induction generalizing y z with
  | simple i => rw [coe_weylCoxeterSystem_simple, T.form_coreflection]
  | one => simp
  | mul u v hu hv => rw [Subgroup.coe_mul]; exact (hu _ _).trans (hv y z)

end TauCeti.CartanDatum.ToralForm

namespace TauCeti.CartanDatum.IsFiniteType

variable {ι X Y : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [AddCommGroup Y]
  {D : CartanDatum ι X Y} (hD : D.IsFiniteType)

/-- The simple roots of the base, indexed by `ι`. -/
local notation "σ" => CartanMatrix.Realisation.rootPairingBaseEquiv (toRealisation hD)

private theorem val_baseEquiv (i : ι) : (σ i : hD.toRealisation.idx) = hD.baseIdx i := by
  rw [CartanMatrix.Realisation.val_rootPairingBaseEquiv_apply,
    ← CartanMatrix.Realisation.baseIdx_apply]

/-- The reflection of the root pairing in a simple root `αᵢ` is the simple reflection `sᵢ` of the
datum. -/
theorem toRootPairing_reflection_baseIdx (i : ι) :
    hD.toRootPairing.reflection (hD.baseIdx i) = D.reflection i := by
  ext x
  simp [RootPairing.reflection_apply, CartanDatum.reflection_apply]

/-- The Weyl group element of the root pairing attached to `αᵢ` acts on `X` by `sᵢ`. -/
theorem ofIdx_baseIdx_smul (i : ι) (x : X) :
    weylGroup.ofIdx hD.toRootPairing (hD.baseIdx i) • x = D.reflection i x := by
  rw [weylGroup.ofIdx_smul, Equiv.reflection_smul, toRootPairing_reflection_baseIdx]

/-- The simple reflections of the root pairing satisfy the Coxeter relations of the datum. -/
private theorem isLiftable_ofIdx : D.coxeterMatrix.IsLiftable
    fun i ↦ weylGroup.ofIdx hD.toRootPairing (hD.baseIdx i) := fun i j ↦ by
  refine weylGroup.ext fun x ↦ ?_
  have h (n : ℕ) : (weylGroup.ofIdx hD.toRootPairing (hD.baseIdx i) *
      weylGroup.ofIdx hD.toRootPairing (hD.baseIdx j)) ^ n • x =
        ((D.reflection i * D.reflection j) ^ n) x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, ih, mul_smul, ofIdx_baseIdx_smul, ofIdx_baseIdx_smul, pow_succ']
      rfl
  rw [h, D.reflection_mul_reflection_pow_coxeterMatrix, one_smul]
  rfl

/-- The homomorphism from the Weyl group of the datum to that of the root pairing with `sᵢ ↦ sᵢ`. -/
private def weylHom : D.weylGroup →* hD.toRootPairing.weylGroup :=
  D.weylCoxeterSystem.lift ⟨_, hD.isLiftable_ofIdx⟩

private theorem weylHom_simple (i : ι) : hD.weylHom (D.weylCoxeterSystem.simple i) =
    weylGroup.ofIdx hD.toRootPairing (hD.baseIdx i) :=
  D.weylCoxeterSystem.lift_apply_simple hD.isLiftable_ofIdx i

private theorem weylHom_smul (w : D.weylGroup) (x : X) :
    hD.weylHom w • x = D.weightAction w x := by
  induction w using D.weylCoxeterSystem.simple_induction generalizing x with
  | simple i => rw [weylHom_simple, ofIdx_baseIdx_smul, weightAction_weylCoxeterSystem_simple]
  | one => simp
  | mul u v hu hv => rw [map_mul, mul_smul, hv, hu, map_mul]; rfl

private theorem weylHom_simple_eq (i : ι) : hD.weylHom (D.weylCoxeterSystem.simple i) =
    (TauCeti.weylCoxeterSystem hD.toRootPairing hD.base).simple (σ i) := by
  rw [weylHom_simple, TauCeti.weylCoxeterSystem_simple]
  exact congrArg _ (hD.val_baseEquiv i).symm

private theorem weylHom_bijective : Function.Bijective hD.weylHom := by
  refine ⟨fun u v h ↦ D.weightAction_injective <| LinearEquiv.ext fun x ↦ ?_, fun w ↦ ?_⟩
  · rw [← hD.weylHom_smul, h, hD.weylHom_smul]
  · induction w using (TauCeti.weylCoxeterSystem hD.toRootPairing hD.base).simple_induction with
    | simple j =>
      exact ⟨_, (hD.weylHom_simple_eq ((σ).symm j)).trans (by rw [Equiv.apply_symm_apply])⟩
    | one => exact ⟨1, map_one _⟩
    | mul u v hu hv =>
      obtain ⟨u, rfl⟩ := hu
      obtain ⟨v, rfl⟩ := hv
      exact ⟨u * v, map_mul ..⟩

/-! ### The Weyl group of the root pairing -/

/-- **The Weyl group of a datum of finite type is that of its root pairing**, compatibly with the
actions on `X` (`TauCeti.CartanDatum.IsFiniteType.weylGroupEquiv_smul`). -/
def weylGroupEquiv : D.weylGroup ≃* hD.toRootPairing.weylGroup :=
  MulEquiv.ofBijective hD.weylHom hD.weylHom_bijective

/-- The identification of the two Weyl groups is compatible with their actions on `X`. -/
@[simp]
theorem weylGroupEquiv_smul (w : D.weylGroup) (x : X) :
    hD.weylGroupEquiv w • x = D.weightAction w x :=
  hD.weylHom_smul w x

/-- The identification of the two Weyl groups matches their simple reflections. -/
theorem weylGroupEquiv_simple (i : ι) : hD.weylGroupEquiv (D.weylCoxeterSystem.simple i) =
    weylGroup.ofIdx hD.toRootPairing (hD.baseIdx i) :=
  hD.weylHom_simple i

/-- The identification of the two Weyl groups sends the simple reflection `sᵢ` of `Y` to that of the
root pairing. -/
@[simp]
theorem weylGroupEquiv_mk_coreflection (i : ι) (h : D.coreflection i ∈ D.weylGroup) :
    hD.weylGroupEquiv ⟨D.coreflection i, h⟩ =
      weylGroup.ofIdx hD.toRootPairing (hD.baseIdx i) := by
  rw [← hD.weylGroupEquiv_simple i, weylCoxeterSystem_simple]

/-- The identification of the two Weyl groups preserves the length. -/
theorem length_weylGroupEquiv (w : D.weylGroup) :
    (TauCeti.weylCoxeterSystem hD.toRootPairing hD.base).length (hD.weylGroupEquiv w) =
      D.weylCoxeterSystem.length w := by
  refine le_antisymm (D.weylCoxeterSystem.length_apply_le_of_map_simple _
    hD.weylGroupEquiv.toMonoidHom σ hD.weylHom_simple_eq w) ?_
  have h := (TauCeti.weylCoxeterSystem hD.toRootPairing hD.base).length_apply_le_of_map_simple
    D.weylCoxeterSystem hD.weylGroupEquiv.symm.toMonoidHom (σ).symm (fun j ↦
      hD.weylGroupEquiv.injective <| (hD.weylGroupEquiv.apply_symm_apply _).trans <| by
        exact (congrArg _ ((σ).apply_symm_apply j).symm).trans
          (hD.weylHom_simple_eq ((σ).symm j)).symm) (hD.weylGroupEquiv w)
  exact (congrArg _ (hD.weylGroupEquiv.symm_apply_apply w)).symm.trans_le h

/-- **Length equals inversions**: the length of `w` in the simple reflections of the datum is the
number of positive roots that `w` makes negative. -/
theorem length_eq_ncard_inversions (w : D.weylGroup) :
    D.weylCoxeterSystem.length w =
      (inversions hD.toRootPairing hD.base (hD.weylGroupEquiv w)).ncard := by
  rw [← hD.length_weylGroupEquiv, length_weylCoxeterSystem_eq]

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
  ((σ).trans (oppositionPerm hD.toRootPairing hD.base)).trans (σ).symm

/-- The involution of `ι` is the opposition involution of the base. -/
private theorem baseIdx_opposition (i : ι) : hD.baseIdx (hD.opposition i) =
    TauCeti.opposition hD.toRootPairing hD.base (hD.baseIdx i) := by
  have h : σ (hD.opposition i) = oppositionPerm hD.toRootPairing hD.base (σ i) :=
    (σ).apply_symm_apply _
  rw [← val_baseEquiv, ← val_baseEquiv, h]
  exact coe_oppositionPerm ..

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
theorem longestElement_mul_self : hD.longestElement * hD.longestElement = 1 :=
  hD.isLongest_longestElement.mul_self

/-- `w₀` acts on `X` as an involution. -/
@[simp]
theorem weightAction_longestElement_longestElement (x : X) :
    D.weightAction hD.longestElement (D.weightAction hD.longestElement x) = x := by
  have h := LinearEquiv.congr_fun (congrArg D.weightAction hD.longestElement_mul_self) x
  rwa [map_mul, map_one] at h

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
  rwa [weightAction_longestElement_root, longestElement_coroot, map_neg, map_neg,
    LinearMap.neg_apply, neg_neg, pairing_root_coroot, pairing_root_coroot] at h

/-- **`i ↦ i*` preserves the symmetrizer**: `d_{i*} = dᵢ`. -/
@[simp]
theorem symmetrizer_opposition (i : ι) : D.symmetrizer (hD.opposition i) = D.symmetrizer i := by
  obtain ⟨T⟩ := D.instNonemptyToralForm
  have hs (j : ι) : (D.symmetrizer j : ℤ) * T.form (D.coroot j) (D.coroot j) = T.scale * 2 := by
    have h := T.form_simpleTorus j (D.coroot j)
    rw [D.pairing_root_coroot_self] at h
    simpa [simpleTorus_def] using h
  have h := T.form_weylGroup hD.longestElement (D.coroot i) (D.coroot i)
  rw [longestElement_coroot, map_neg, map_neg, LinearMap.neg_apply, neg_neg] at h
  have h0 : T.form (D.coroot i) (D.coroot i) ≠ 0 := fun h0 ↦ by
    have := hs i
    have := T.scale_pos
    rw [h0] at *
    omega
  have h1 := (hs (hD.opposition i)).trans (hs i).symm
  rw [h] at h1
  exact_mod_cast mul_right_cancel₀ h0 h1

/-! ### Dominant weights and the positive cone -/

/-- The dominant weights of the datum are those in the dominant chamber of its root pairing. -/
theorem isDominant_iff_mem_dominantChamber {lam : X} :
    D.IsDominant lam ↔ lam ∈ dominantChamber hD.toRootPairing hD.base := by
  rw [isDominant_iff, mem_dominantChamber]
  refine ⟨fun h j hj ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := hD.mem_support_base_iff.mp hj
    simpa [coweight_def] using h i
  · simpa [coweight_def] using h _ (hD.baseIdx_mem_support i)

/-- **`-w₀` preserves the dominant weights.** -/
theorem isDominant_neg_weightAction_longestElement_iff {lam : X} :
    D.IsDominant (-D.weightAction hD.longestElement lam) ↔ D.IsDominant lam := by
  have := hD.toRootPairing.flip_isReduced
  have h {x : X} (hx : D.IsDominant x) : D.IsDominant (-D.weightAction hD.longestElement x) := by
    rw [hD.isDominant_iff_mem_dominantChamber] at hx ⊢
    rw [← hD.weylGroupEquiv_smul, weylGroupEquiv_longestElement]
    exact neg_smul_mem_dominantChamber_longestElement hx
  exact ⟨fun hx ↦ by simpa using h hx, h⟩

/-- **`-w₀` preserves `Q⁺`**, the submonoid of `X` generated by the simple roots. -/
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

include hD in
/-- **Every orbit of the Weyl group in `X` contains exactly one dominant weight.** -/
theorem existsUnique_isDominant_weightAction (x : X) :
    ∃! y, (∃ w, D.weightAction w x = y) ∧ D.IsDominant y := by
  have h := existsUnique_mem_orbit_inter_dominantChamber hD.toRootPairing hD.base x
  refine (existsUnique_congr fun y ↦ ?_).mp h
  rw [mem_inter_iff, hD.isDominant_iff_mem_dominantChamber, MulAction.mem_orbit_iff,
    ← hD.weylGroupEquiv.exists_congr_right]
  simp

end TauCeti.CartanDatum.IsFiniteType
