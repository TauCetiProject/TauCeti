/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Restriction
public import TauCeti.FieldTheory.WeilGroup.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Basic
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.Galois.ZHat
import TauCeti.FieldTheory.Finite.Minpoly.Orbit
import TauCeti.FieldTheory.KrullTopology
import TauCeti.NumberTheory.LocalField.DenseSubfield
import TauCeti.NumberTheory.LocalField.EqualCharacteristic
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.DenseRange

/-!
# The local Weil map of a field over a finite field

Let `F` be a field over a finite field `k`, for instance the function field of a curve over `k`, and
let `L` be a nonarchimedean local field over `F`, for instance the completion of `F` at a place. Let
`E/F` be a normal extension, usually an algebraic closure, and `j : E →ₐ[F] Lᵃˡᵍ` an embedding
over `F`. Restriction along `j` is a continuous homomorphism `G_L → Gal(E/F)`
(`AlgHom.restrictAbsoluteGaloisGroup`). This file shows that it maps the Weil group `W_L` of the
local field into the Weil group `W_F` of `F` over `k`. The resulting homomorphism is the **local
Weil map**

`TauCeti.ClassFieldTheory.localWeilMap k j : WeilGroup L →* weilSubgroup k F E`.

The reason is that the constants of `E`, the elements algebraic over `k`, are unramified over `L`.
If the residue field of `L` has `(#k) ^ d` elements, the arithmetic Frobenius of the maximal
unramified extension of `L` acts on the constants as the `d`-th power of the Frobenius
`x ↦ x ^ #k`. So an element of `W_L` of geometric degree `n`
(`TauCeti.ClassFieldTheory.weilGeometricDegree`) is mapped to an element of Weil degree `d n`
(`TauCeti.HasWeilDegree`), which is also normalized by geometric Frobenius elements. If `E` has
infinitely many constants, the Weil degree of an element is unique and gives the homomorphism
`TauCeti.weilSubgroup.degree` from `W_F` to `ℤ`. In this case the local Weil map multiplies
geometric degrees by `d`.

Every element of `Gal(E/F)` is the product of an element of the image of `G_L` and one of `W_F`.
Hence the local Weil maps along two embeddings differ by conjugation by an element of `W_F` and one
of `G_L`. The element of `G_L` enters because two embeddings differ by an element of `Gal(E/F)`,
which need not lie in `W_F`.

## Main definitions

* `TauCeti.ClassFieldTheory.localWeilMap k j`: the local Weil map `W_L →* W_F`.

## Main results

* `TauCeti.ClassFieldTheory.hasWeilDegree_restrictAbsoluteGaloisGroup`: the image of an element of
  geometric degree `n` has Weil degree `d n`.
* `TauCeti.ClassFieldTheory.degree_localWeilMap`: if `E` has infinitely many constants, the local
  Weil map multiplies geometric degrees by `d`.
* `TauCeti.ClassFieldTheory.comap_localWeilMap_ker_degree`: if `E` has infinitely many constants,
  the elements of `W_L` whose image has degree `0` are those of the inertia group.
* `TauCeti.ClassFieldTheory.exists_restrictAbsoluteGaloisGroup_mul_eq`: `Gal(E/F)` is the product of
  the image of `G_L` and `W_F`.
* `TauCeti.ClassFieldTheory.exists_localWeilMap_eq_conj_comp`: the effect of another choice of `j`.
* `TauCeti.ClassFieldTheory.injective_localWeilMap`: if `F` is dense in `L` and `E` is separably
  closed, the local Weil map is injective, because `G_L → Gal(E/F)` is.

## References

* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and `L`-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Amer. Math. Soc., 1979, §1.
-/

public section

noncomputable section

open ValuativeRel

namespace TauCeti.ClassFieldTheory

variable {F L E : Type*} [Field F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra F L] [Field E] [Algebra F E] [Normal F E]

/-! ### The degree of the restriction of an element of the local Weil group -/

variable {k : Type*} [Field k] [Fintype k] [Algebra k E] {d : ℕ}

/-- **An element of geometric degree `n` of the local Weil group has Weil degree `d n` over `k`**,
if the residue field has `(#k) ^ d` elements. Both degrees are normalized by geometric Frobenius
elements. -/
theorem hasWeilDegree_restrictAbsoluteGaloisGroup (hd : Nat.card 𝓀[L] = Fintype.card k ^ d)
    (j : E →ₐ[F] AlgebraicClosure L) (w : WeilGroup L) :
    HasWeilDegree k (j.restrictAbsoluteGaloisGroup (weilToAbsolute L w))
      (weilGeometricDegree L w ^ d) := by
  rw [hasWeilDegree_def]
  intro c
  let f : algebraicClosure k E →+* AlgebraicClosure L :=
    (j : E →+* AlgebraicClosure L).comp (algebraMap (algebraicClosure k E) E)
  let g : algebraicClosure k E →+* maximalUnramifiedExtension L (AlgebraicClosure L) :=
    f.codRestrict _ (f.apply_mem_maximalUnramifiedExtension k)
  have h : -(weilGeometricDegree L w ^ d).toAdd = d * (weilDegree L w).toAdd := by simp
  rw [h]
  -- Both sides are read in the maximal unramified extension of `L`, where `j c` is `g c`.
  refine j.injective ((j.restrictAbsoluteGaloisGroup_commutes _ _).trans ?_)
  refine (restrictMaximalUnramifiedHom_coe_apply (weilToAbsolute L w) (g c)).symm.trans ?_
  rw [restrictMaximalUnramifiedHom_weilToAbsolute, maximalUnramifiedFrobenius_zpow_apply_ringHom hd,
    RingHom.codRestrict_apply]
  -- `f` is `j` on the constants, by definition of `f`.
  rfl

/-! ### The local Weil map -/

/-- If the finite field `k` maps to `L`, the cardinality of the residue field of `L` is a positive
power of that of `k`. -/
private theorem exists_natCard_residueField_eq_fintypeCard_pow (f : k →+* L) :
    ∃ d ≠ 0, Nat.card 𝓀[L] = Fintype.card k ^ d := by
  let := f.toAlgebra
  rw [← Nat.card_eq_fintype_card]
  exact IsNonarchimedeanLocalField.exists_natCard_residueField_eq_pow L k

variable [Algebra k F]

variable (k) in
/-- Restriction to `E` maps the Weil group of `L` into the Weil group of `F` over `k`. -/
theorem restrictAbsoluteGaloisGroup_weilToAbsolute_mem_weilSubgroup
    (j : E →ₐ[F] AlgebraicClosure L) (w : WeilGroup L) :
    j.restrictAbsoluteGaloisGroup (weilToAbsolute L w) ∈ weilSubgroup k F E := by
  obtain ⟨d, -, hd⟩ :=
    exists_natCard_residueField_eq_fintypeCard_pow ((algebraMap F L).comp (algebraMap k F))
  exact (hasWeilDegree_restrictAbsoluteGaloisGroup hd j w).mem_weilSubgroup

variable (k) in
/-- **The local Weil map** `W_L →* W_F` along an embedding `j : E →ₐ[F] Lᵃˡᵍ`, for a field `F` over
the finite field `k`, a nonarchimedean local field `L` over `F` and a normal extension `E/F`: the
restriction along `j` of automorphisms in the Weil group of `L`. -/
def localWeilMap (j : E →ₐ[F] AlgebraicClosure L) : WeilGroup L →* weilSubgroup k F E :=
  ((j.restrictAbsoluteGaloisGroup : Field.absoluteGaloisGroup L →* Gal(E/F)).comp
    (weilToAbsolute L)).codRestrict _
      (restrictAbsoluteGaloisGroup_weilToAbsolute_mem_weilSubgroup k j)

/-- The local Weil map is the restriction of `G_L → Gal(E/F)` to the Weil groups. -/
@[simp]
theorem coe_localWeilMap (j : E →ₐ[F] AlgebraicClosure L) (w : WeilGroup L) :
    (localWeilMap k j w : Gal(E/F)) = j.restrictAbsoluteGaloisGroup (weilToAbsolute L w) :=
  (rfl)

/-- The embedding `j` intertwines `localWeilMap k j w` with `w`. -/
theorem localWeilMap_commutes (j : E →ₐ[F] AlgebraicClosure L) (w : WeilGroup L) (x : E) :
    j ((localWeilMap k j w : Gal(E/F)) x) = (weilToAbsolute L w).toRingEquiv (j x) := by
  rw [coe_localWeilMap, j.restrictAbsoluteGaloisGroup_commutes]

/-- **The local Weil map is injective** if `F` is dense in `L` and `E` is separably closed. -/
theorem injective_localWeilMap [IsSepClosed E] (hF : DenseRange (algebraMap F L))
    (j : E →ₐ[F] AlgebraicClosure L) : Function.Injective (localWeilMap k j) := fun v w h ↦
  injective_weilToAbsolute L <| j.injective_restrictAbsoluteGaloisGroup_of_denseRange hF <| by
    simpa using congrArg Subtype.val h

section Degree

variable [Infinite (algebraicClosure k E)]

/-- **The local Weil map multiplies geometric degrees by `d`**, if the residue field of `L` has
`(#k) ^ d` elements and `E` has infinitely many constants. -/
theorem degree_localWeilMap (hd : Nat.card 𝓀[L] = Fintype.card k ^ d)
    (j : E →ₐ[F] AlgebraicClosure L) (w : WeilGroup L) :
    weilSubgroup.degree k F E (localWeilMap k j w) = weilGeometricDegree L w ^ d :=
  weilSubgroup.degree_eq_iff.2 <| by
    rw [coe_localWeilMap]
    exact hasWeilDegree_restrictAbsoluteGaloisGroup hd j w

/-- The degrees of the elements in the image of the local Weil map are the multiples of `d`, if the
residue field of `L` has `(#k) ^ d` elements. -/
theorem range_degree_comp_localWeilMap (hd : Nat.card 𝓀[L] = Fintype.card k ^ d)
    (j : E →ₐ[F] AlgebraicClosure L) :
    ((weilSubgroup.degree k F E).comp (localWeilMap k j)).range =
      Subgroup.zpowers (Multiplicative.ofAdd (d : ℤ)) := by
  ext n
  rw [MonoidHom.mem_range, Subgroup.mem_zpowers_iff]
  simp only [MonoidHom.comp_apply, degree_localWeilMap hd]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨-(weilDegree L w).toAdd, Multiplicative.toAdd.injective (by simp [mul_comm])⟩
  · rintro ⟨m, rfl⟩
    obtain ⟨w, hw⟩ := surjective_weilDegree L (Multiplicative.ofAdd (-m))
    exact ⟨w, Multiplicative.toAdd.injective (by simp [hw, mul_comm])⟩

/-- **The local Weil map detects inertia**: the elements of `W_L` whose image in `W_F` has degree
`0` are those of the inertia group, the kernel of `weilDegree`. -/
theorem comap_localWeilMap_ker_degree (j : E →ₐ[F] AlgebraicClosure L) :
    (weilSubgroup.degree k F E).ker.comap (localWeilMap k j) = (weilDegree L).ker := by
  obtain ⟨d, hd0, hd⟩ :=
    exists_natCard_residueField_eq_fintypeCard_pow ((algebraMap F L).comp (algebraMap k F))
  ext w
  rw [Subgroup.mem_comap, MonoidHom.mem_ker, MonoidHom.mem_ker, degree_localWeilMap hd,
    pow_eq_one_iff_left hd0, weilGeometricDegree_apply, inv_eq_one]

/-- The local Weil map sends the inertia group into the kernel of the degree. -/
theorem localWeilMap_inertiaToWeil_mem_ker_degree (j : E →ₐ[F] AlgebraicClosure L)
    (σ : inertiaSubgroup L) :
    localWeilMap k j (inertiaToWeil L σ) ∈ (weilSubgroup.degree k F E).ker :=
  (comap_localWeilMap_ker_degree j).ge (weilDegree_inertiaToWeil σ)

end Degree

/-! ### The dependence on the embedding -/

variable (k) in
/-- **The Galois group is the product of the local Galois group and the global Weil group**: every
element of `Gal(E/F)` is the product of an element of the image of `G_L` and one of `W_F`. Since two
embeddings `j` differ by an element of `Gal(E/F)`, the local Weil maps along them differ by
conjugations by elements of `W_F` and `G_L` (`exists_localWeilMap_eq_conj_comp`). -/
theorem exists_restrictAbsoluteGaloisGroup_mul_eq
    (j : E →ₐ[F] AlgebraicClosure L) (τ : Gal(E/F)) :
    ∃ (g : Field.absoluteGaloisGroup L) (u : weilSubgroup k F E),
      j.restrictAbsoluteGaloisGroup g * u = τ := by
  -- The Galois group over `k` of the constants of `E` is topologically generated by Frobenius. The
  -- image of `G_L` in it is closed and contains a positive power of Frobenius, so it is open.
  -- `weilSubgroup` depends only on the structure of `k`-algebra on `E`, so that on `F` may be
  -- changed by an automorphism of `k` to be compatible with it.
  obtain ⟨σ, hσ⟩ := RingHom.exists_comp_ringEquiv_eq_of_finite
    ((algebraMap F E).comp (algebraMap k F)) (algebraMap k E)
  let : Algebra k F := ((algebraMap k F).comp (σ : k →+* k)).toAlgebra
  have : IsScalarTower k F E := .of_algebraMap_eq' hσ.symm
  let C := algebraicClosure k E
  let φ := _root_.FiniteField.frobeniusAlgEquivOfAlgebraic k C
  -- Restriction of automorphisms of `E` over `F` to the constants, and its values.
  let r : Gal(E/F) →* Gal(C/k) := C.val.restrictNormalHom.comp (AlgEquiv.restrictScalarsHom k)
  have hr (σ : Gal(E/F)) (c : C) : (r σ c : E) = σ c := C.val.restrictNormalHom_commutes _ c
  have hrc : Continuous r :=
    C.val.continuous_restrictNormalHom.comp (AlgEquiv.continuous_restrictScalarsHom k F E)
  let R : Field.absoluteGaloisGroup L →* Gal(C/k) :=
    r.comp (j.restrictAbsoluteGaloisGroup : Field.absoluteGaloisGroup L →* Gal(E/F))
  have hR : IsClosed (R.range : Set Gal(C/k)) :=
    (isCompact_range (hrc.comp j.restrictAbsoluteGaloisGroup.continuous_toFun)).isClosed
  -- An element of `W_L` of degree one acts on the constants as a positive power of Frobenius.
  obtain ⟨d, hd0, hd⟩ :=
    exists_natCard_residueField_eq_fintypeCard_pow ((algebraMap F L).comp (algebraMap k F))
  obtain ⟨w, hw⟩ := surjective_weilDegree L (Multiplicative.ofAdd 1)
  have hφ : φ ^ d ∈ R.range := by
    refine ⟨weilToAbsolute L w, AlgEquiv.ext fun c ↦ Subtype.ext ?_⟩
    refine (hr _ c).trans
      ((hasWeilDegree_def.1 (hasWeilDegree_restrictAbsoluteGaloisGroup hd j w) c).trans ?_)
    simp [hw, φ, C]
  -- So the image of `G_L` is open, and the powers of Frobenius are dense.
  have hdense : DenseRange fun n : ℤ ↦ φ ^ n := by
    rw [DenseRange, ← Subgroup.coe_zpowers, dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe,
      FiniteField.topologicalClosure_zpowers_frobeniusAlgEquivOfAlgebraic, Subgroup.coe_top]
  obtain ⟨n, _, ⟨g, rfl⟩, hn⟩ := hdense.exists_mul_eq
    (Subgroup.isOpen_of_isClosed_of_pow_mem hdense hR hd0 hφ) (r τ)⁻¹
  refine ⟨g⁻¹, ⟨j.restrictAbsoluteGaloisGroup g * τ, ?_⟩, by simp⟩
  refine (hasWeilDegree_def (n := Multiplicative.ofAdd n).2 fun c ↦ ?_).mem_weilSubgroup
  have hrτ : r (j.restrictAbsoluteGaloisGroup g * τ) = φ ^ (-n) := by
    rw [map_mul, zpow_neg]
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← mul_assoc]
    exact mul_eq_one_iff_eq_inv.2 hn
  rw [← hr, hrτ, toAdd_ofAdd]

/-- Precomposing `j` with an element of the Weil group `W_F` conjugates the local Weil map by this
element. -/
theorem localWeilMap_comp (j : E →ₐ[F] AlgebraicClosure L) (u : weilSubgroup k F E)
    (w : WeilGroup L) :
    localWeilMap k (j.comp ((u : Gal(E/F)) : E →ₐ[F] E)) w = u⁻¹ * localWeilMap k j w * u :=
  Subtype.ext <| by simp [j.restrictAbsoluteGaloisGroup_comp]

/-- Precomposing `j` with the restriction of an element `g` of `G_L` amounts to conjugating the
elements of `W_L` by `g⁻¹`. -/
theorem localWeilMap_comp_restrictAbsoluteGaloisGroup (j : E →ₐ[F] AlgebraicClosure L)
    (g : Field.absoluteGaloisGroup L) (w : WeilGroup L) :
    localWeilMap k (j.comp (j.restrictAbsoluteGaloisGroup g : E →ₐ[F] E)) w =
      localWeilMap k j (weilConj L g⁻¹ w) :=
  Subtype.ext <| by simp [j.restrictAbsoluteGaloisGroup_comp]

/-- **The dependence of the local Weil map on the embedding.** For two embeddings `j` and `j'` there
are `u ∈ W_F` and `g ∈ G_L` such that the local Weil map along `j'` is the one along `j`, preceded
by conjugation by `g` and followed by conjugation by `u`. Conjugation by `g` preserves the degree
(`weilDegree_weilConj`) and hence inertia. -/
theorem exists_localWeilMap_eq_conj_comp (j j' : E →ₐ[F] AlgebraicClosure L) :
    ∃ (u : weilSubgroup k F E) (g : Field.absoluteGaloisGroup L),
      localWeilMap k j' =
        ((MulAut.conj u).toMonoidHom.comp (localWeilMap k j)).comp (weilConj L g).toMonoidHom := by
  obtain ⟨τ, rfl⟩ := j.exists_comp_eq_of_normal j'
  obtain ⟨g, u, rfl⟩ := exists_restrictAbsoluteGaloisGroup_mul_eq k j τ
  refine ⟨u⁻¹, g⁻¹, MonoidHom.ext fun w ↦ Subtype.ext ?_⟩
  simp [j.restrictAbsoluteGaloisGroup_comp, mul_assoc]

end TauCeti.ClassFieldTheory
