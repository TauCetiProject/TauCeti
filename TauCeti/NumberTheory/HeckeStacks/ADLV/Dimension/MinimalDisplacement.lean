/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.MinimalDisplacement
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Basic
public import TauCeti.GroupTheory.TwistedConjClasses
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Iwahori
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Fiber
import TauCeti.FieldTheory.IntermediateField.Adjoin.AlgebraicClosure
import TauCeti.FieldTheory.IntermediateField.Adjoin.AlgebraicIndependent
import TauCeti.NumberTheory.HeckeStacks.ADLV.Dimension.Basic
import TauCeti.NumberTheory.HeckeStacks.ADLV.FieldExtension
import TauCeti.NumberTheory.HeckeStacks.ADLV.Levi.Reduction
import TauCeti.NumberTheory.HeckeStacks.ADLV.MinimalDisplacement
import TauCeti.RingTheory.AlgebraicIndependent.AlgebraicallyClosed
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.ResidueField

/-!
# The dimension of affine Deligne–Lusztig varieties of elements of minimal displacement

Let `k` be a field of characteristic `p`, let `b ∈ GL_n(W(k)[1/p])` and let `σ` be a nontrivial
power of the Witt vector Frobenius. Let `w` be an element of the Iwahori–Weyl group `ℤ ^ n ⋊ S_n`
with linear part `τ` and monomial lift `m_w` for the uniformizer `p`. Suppose that `w` moves a point
`y` of the closed fundamental alcove `y 0 ≥ y 1 ≥ ⋯ ≥ y 0 - 1` by a vector `ν` which is fixed by
`τ`. This file computes the dimension of the affine Deligne–Lusztig locus `X_w(b)` in the Witt
vector affine flag variety (`TauCeti.ADLV.wittIwahoriLocus`): if `b` is `σ`-conjugate to `m_w` over
an algebraically closed field, then

`dim X_w(b) = ℓ(w) - ⟨2ρ, ν_w⟩`

for the dominant Newton point `ν_w` of `w`, and otherwise `X_w(b)` has no points over perfect
fields.

If `w` is straight, then the right side is `0`. The other extreme are the elements which fix a point
of the closed fundamental alcove, for instance all permutations: there `ν = 0`, the element `b` is
`σ`-conjugate to `1`, and `dim X_w(b) = ℓ(w)`, as for classical Deligne–Lusztig varieties.

For elements `w` of minimal length in their conjugacy class, the formula is Theorem 4.8 of [He14].
Every element of the Iwahori–Weyl group reduces to one with such a point `y` by conjugations with
simple affine reflections which do not increase the length
(`TauCeti.GeneralLinear.exists_twistedReduces_minimalDisplacement`). Conjugations by transpositions
of adjacent indices preserve the dimension if they preserve the length
(`TauCeti.ADLV.dimension_wittIwahoriLocus_eq_of_eq`). To obtain the theorem from this file, one also
needs this for the remaining simple affine reflection.

## The proof

Let `M` be the centralizer of `ν` and `I` the Iwahori subgroup. Over an algebraically closed field
every point of `X_w(b)` is of the form `g L`, where `L` is the standard chain of lattices and
`g⁻¹ b σ(g) = l m_w` for some `l ∈ M ∩ I`. The reduction `C` of `l` belongs to a Borel subgroup `B`
over the residue field, with entries at the positions of `TauCeti.GeneralLinear.borelPairs y ν`. If
`l` and `l'` have the same reduction, then `l m_w` and `l' m_w` are `σ`-conjugate by an element of
`I` with reduction `1`. If `g` is replaced by `g h` for `h ∈ I` with reduction `J`, then `C` is
replaced by `C'` with `C τ(σ(J)) = J C'`, where `J` and `τ(σ(J))` belong to `B`. So `J` has entries
at the pairs in `borelPairs y ν` which `τ` maps into this set. The dimension is therefore the number
`d` of the pairs which `τ` does not map into this set, and `d = ℓ(w) - ⟨2ρ, ν_w⟩` by
`TauCeti.GeneralLinear.iwahoriWeylLength_eq_card_add_toLinearMap_dominantNewtonPoint`.

The proof makes this count precise for the transcendence degrees of points:

* For the upper bound, multiply a representative `g` of a point over `K` by an element of `I` with a
  generic reduction `J` over an extension field. The result is defined, up to an element of `I` with
  reduction `1`, over a field `E` of transcendence degree at most `|borelPairs y ν|`. The point is
  defined over the intersection of `K` and `E`, and the entries of `J` belong to the compositum.
* For the lower bound, take the point of an element `l` with generic reduction.

## Main results

* `TauCeti.ADLV.nonempty_wittIwahoriLocus_obj_iff_of_minimalDisplacement`: `X_w(b)` has a point over
  an algebraically closed field `K` of characteristic `p` if and only if `b` and `m_w` are
  `σ`-conjugate over `K`.
* `TauCeti.ADLV.dimension_wittIwahoriLocus_le_of_minimalDisplacement`: `dim X_w(b) ≤ d`, without a
  condition on `b`.
* `TauCeti.ADLV.dimension_wittIwahoriLocus_eq_card_iff_of_minimalDisplacement` and
  `TauCeti.ADLV.dimension_wittIwahoriLocus_eq_bot_iff_of_minimalDisplacement`: the dimension is `d`
  if `b` and `m_w` are `σ`-conjugate over an algebraically closed extension field of characteristic
  `p`, and `⊥` if they are not.
* `TauCeti.ADLV.exists_dimension_wittIwahoriLocus_eq_of_minimalDisplacement`: the dimension formula
  `dim X_w(b) = ℓ(w) - ⟨2ρ, ν_w⟩`.
* `TauCeti.ADLV.dimension_wittIwahoriLocus_eq_iwahoriWeylLength_iff_of_fixedPoint` and
  `TauCeti.ADLV.dimension_wittIwahoriLocus_one_inr`: if `w` fixes a point of the closed fundamental
  alcove, then `dim X_w(b) = ℓ(w)` if and only if `b` is `σ`-conjugate to `1`. In particular
  `dim X_w(1) = ℓ(w)` for permutations `w`.

## References

* [He14] X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of
  Math. 179 (2014), 367–404, Theorem 4.8.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, Theorem 3.2.
* X. He and S. Nie, *Minimal length elements of extended affine Weyl groups*, Compositio Math. 150
  (2014), 1903–1927, for the points of minimal displacement.
-/

public section

open CategoryTheory Equiv IsLocalRing Matrix MonoidHom TauCeti.CommAlgCat
  TauCeti.FunctorOfPoints.Perfect WittVector

namespace TauCeti.ADLV

open AffineGrassmannian GeneralLinear ProjectiveLattice

universe v w u

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

/-- The unit `p` of `W(A)[1/p]`. -/
local notation "ϖ" A:max => IsLocalization.Away.algebraMap_isUnit
  (S := Localization.Away (p : WittVector p A)) (p : WittVector p A)

/-- `W(A)[1/p]`. -/
local notation "𝕃" A:max => Localization.Away (p : WittVector p A)

variable {n r : ℕ} {y ν : Fin n → ℚ}
  {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)}

/-- The Iwahori subgroup of `GL_n(W(K)[1/p])`. -/
local notation "I" K:max => Subgroup.map
  (GeneralLinearGroup.map (algebraMap (WittVector p K) (Localization.Away (p : WittVector p K))))
  (iwahori (Fin n) (WittVector p K))

section Reduction

variable {K : Type*} [Field K] [CharP K p] [PerfectRing K p]

/-- The matrix `C` over `K` is the reduction of `g` in the sense of `IsLeviReduction`, where the
residue field of `W(K)` is identified with `K`. -/
private def Red (y ν : Fin n → ℚ) (g : GL (Fin n) (𝕃 K)) (C : Matrix (Fin n) (Fin n) K) : Prop :=
  IsLeviReduction (p : 𝕎 K) y ν g.val (C.map (residueFieldEquiv p K).symm)

private theorem exists_red {g : GL (Fin n) (𝕃 K)} (hg : g ∈ I K) :
    ∃ C, Red y ν g C ∧ ∀ i, C i i ≠ 0 := by
  obtain ⟨C, hC, hd⟩ := exists_isLeviReduction_of_mem (y := y) (ν := ν)
    (WittVector.irreducible p).maximalIdeal_eq hg
  refine ⟨C.map (residueFieldEquiv p K), ?_, fun i ↦ by simpa using hd i⟩
  simpa [Red, Matrix.map_map, Function.comp_def] using hC

variable {N : Type*} [Field N] [CharP N p] [PerfectRing N p] [Algebra K N]

private theorem Red.map {g : GL (Fin n) (𝕃 K)} {C : Matrix (Fin n) (Fin n) K} (h : Red y ν g C) :
    Red y ν (wittMapGL N g) (C.map (algebraMap K N)) := by
  have := IsLeviReduction.map (f := fun c ↦ (residueFieldEquiv p N).symm
    (algebraMap K N (residueFieldEquiv p K c))) (map_natCast _ p)
    (Localization.awayNatCastMap_algebraMap p (WittVector.map (algebraMap K N)))
    (fun x ↦ (RingEquiv.eq_symm_apply _).2 (residueFieldEquiv_residue_map (algebraMap K N) x)) h
  simpa [Red, wittMapGL_def, Matrix.map_map, Function.comp_def] using this

private theorem Red.exists_map_eq {g : GL (Fin n) (𝕃 K)} {D : Matrix (Fin n) (Fin n) N}
    (h : Red y ν (wittMapGL N g) D) :
    ∃ C : Matrix (Fin n) (Fin n) K, C.map (algebraMap K N) = D := by
  let := IsFractionRing.toField (𝕎 K) (K := 𝕃 K)
  let := IsFractionRing.toField (𝕎 N) (K := 𝕃 N)
  rw [Red, wittMapGL_def, GeneralLinearGroup.val_map_apply] at h
  obtain ⟨C, -, hC⟩ := IsLeviReduction.exists_map_eq (z := g.val)
    (f := fun c ↦ (residueFieldEquiv p N).symm (algebraMap K N (residueFieldEquiv p K c)))
    (WittVector.irreducible p) (map_natCast _ p)
    (Localization.awayNatCastMap_algebraMap p (WittVector.map (algebraMap K N)))
    (fun x ↦ (RingEquiv.eq_symm_apply _).2 (residueFieldEquiv_residue_map (algebraMap K N) x)) h
  refine ⟨C.map (residueFieldEquiv p K), ?_⟩
  ext i j
  apply (residueFieldEquiv p N).symm.injective
  exact congrFun₂ hC i j

private theorem exists_mem_red {C : Matrix (Fin n) (Fin n) K}
    (hC : ∀ i j, (i, j) ∉ borelPairs y ν → C i j = 0) (hd : ∀ i, C i i ≠ 0) :
    ∃ g ∈ leviSubgroup ν (𝕃 K) ⊓ I K, Red y ν g C ∧ ∀ i j, C i j = 0 → g i j = 0 := by
  obtain ⟨g, hg, h, h0⟩ := exists_mem_isLeviReduction (L := 𝕃 K) (y := y) (ν := ν)
    (WittVector.irreducible p).not_isUnit (C := C.map (residueFieldEquiv p K).symm)
    (fun i j hij ↦ by simp [hC i j hij]) (fun i ↦ by simpa using hd i)
  exact ⟨g, hg, h, fun i j hij ↦ h0 i j (by simp [hij])⟩

private theorem Red.isUnit_det {g : GL (Fin n) (𝕃 K)} {C : Matrix (Fin n) (Fin n) K}
    (h : Red y ν g C) (hd : ∀ i, C i i ≠ 0) : IsUnit C.det := by
  have h := IsLeviReduction.isUnit_det h fun i ↦ by simpa using hd i
  rwa [← RingEquiv.mapMatrix_apply, ← RingEquiv.map_det, MulEquiv.isUnit_map] at h

private theorem Red.mul_of_one {g h : GL (Fin n) (𝕃 K)} {C : Matrix (Fin n) (Fin n) K}
    (hy : Antitone y) (hy' : ∀ i j, y i - y j ≤ 1) (hg : g ∈ leviSubgroup ν (𝕃 K))
    (hC : Red y ν g C) (hh : Red y ν h 1) : Red y ν (g * h) C := by
  have := IsLeviReduction.mul (WittVector.irreducible p).not_isUnit hy hy' hC hh
    fun i j l _ hij ↦ by rw [(mem_leviSubgroup ν).1 hg i j hij, zero_mul]
  simpa [Red] using this

variable (hy : Antitone y) (hy' : ∀ i j, y i - y j ≤ 1)
  (hw : ∀ i, y i + (w.left (w.right i)).toAdd = y (w.right i) + ν i)
  (hν : ∀ i, ν (w.right i) = ν i)

include hy hy' hw hν

/-- `mul_submatrix_eq_mul_of_twistedConjugate_eq` for matrices over `K`. -/
private theorem mul_eq_mul_of_red {x x' g : GL (Fin n) (𝕃 K)} {C C' D : Matrix (Fin n) (Fin n) K}
    (hx : x ∈ leviSubgroup ν (𝕃 K) ⊓ I K) (hx' : x' ∈ leviSubgroup ν (𝕃 K) ⊓ I K) (hg : g ∈ I K)
    (hC : Red y ν x C) (hC' : Red y ν x' C') (hD : Red y ν g D)
    (h : (wittFrobeniusGL p _ r K).twistedConjugate (x * iwahoriWeylLift (ϖ K).unit w) g =
      x' * iwahoriWeylLift (ϖ K).unit w) :
    (∀ i j, D i j ≠ 0 → (i, j) ∈ borelPairs y ν ∧ (w.right i, w.right j) ∈ borelPairs y ν) ∧
      C * (D.map (· ^ p ^ r)).submatrix w.right.symm w.right.symm = D * C' := by
  rw [wittFrobeniusGL_def] at h
  obtain ⟨h₁, h₂⟩ := mul_submatrix_eq_mul_of_twistedConjugate_eq
    (Localization.awayNatCastMap_algebraMap p _) (map_natCast _ p) (IsUnit.unit_spec _) hy hy' hw hν
    (residue_frobenius_pow r) (WittVector.irreducible p).maximalIdeal_eq hx hx' hg hC hC' hD h
  refine ⟨fun i j hij ↦ h₁ i j (by simpa using hij), ?_⟩
  apply Matrix.map_injective (residueFieldEquiv p K).symm.injective
  beta_reduce
  rw [Matrix.map_mul, Matrix.map_mul, ← h₂]
  congr 1
  ext i j
  simp

/-- `exists_twistedConjugate_eq_of_isLeviReduction` for matrices over `K`. -/
private theorem exists_twistedConjugate_eq_of_red [IsAlgClosed K] (hr : r ≠ 0)
    {x x' : GL (Fin n) (𝕃 K)} {C : Matrix (Fin n) (Fin n) K}
    (hx : x ∈ leviSubgroup ν (𝕃 K) ⊓ I K) (hx' : x' ∈ leviSubgroup ν (𝕃 K) ⊓ I K)
    (hC : Red y ν x C) (hC' : Red y ν x' C) : ∃ g ∈ I K, Red y ν g 1 ∧
      (wittFrobeniusGL p _ r K).twistedConjugate (x * iwahoriWeylLift (ϖ K).unit w) g =
        x' * iwahoriWeylLift (ϖ K).unit w := by
  let := IsFractionRing.toField (𝕎 K) (K := 𝕃 K)
  obtain ⟨g, hg, hg1, h⟩ := exists_twistedConjugate_eq_of_isLeviReduction (WittVector.irreducible p)
    (Localization.awayNatCastMap_algebraMap p _) (map_natCast _ p) (IsUnit.unit_spec _) hy hy' hw hν
    (residue_frobenius_pow r) hr hx hx' hC hC'
  exact ⟨g, hg.2, by simpa [Red] using hg1, by rwa [wittFrobeniusGL_def]⟩

omit hy hy' in
/-- Let `D` have nonzero diagonal entries, and let its nonzero entries be at pairs in
`borelPairs y ν` which `w` maps into this set. Then `D` is the reduction of an element `h` of
`M ∩ I` which `σ`-conjugates `(M ∩ I) m_w` into itself. -/
private theorem exists_twistedConjugate_mul_eq {x : GL (Fin n) (𝕃 K)}
    (hx : x ∈ leviSubgroup ν (𝕃 K) ⊓ I K) {D : Matrix (Fin n) (Fin n) K} (hd : ∀ i, D i i ≠ 0)
    (hD : ∀ i j, D i j ≠ 0 → (i, j) ∈ borelPairs y ν ∧
      (w.right i, w.right j) ∈ borelPairs y ν) :
    ∃ h ∈ leviSubgroup ν (𝕃 K) ⊓ I K, Red y ν h D ∧ ∃ l ∈ leviSubgroup ν (𝕃 K) ⊓ I K,
      (wittFrobeniusGL p _ r K).twistedConjugate (x * iwahoriWeylLift (ϖ K).unit w) h =
        l * iwahoriWeylLift (ϖ K).unit w := by
  obtain ⟨h, hh, hhD, h0⟩ := exists_mem_red
    (fun i j hij ↦ not_not.1 fun hne ↦ hij (hD i j hne).1) hd
  have hc := iwahoriWeylLift_mul_mul_inv_mem_leviSubgroup_inf_iwahori (u := (ϖ K).unit)
    (IsUnit.unit_spec _) hw hν (WittVector.irreducible p).maximalIdeal_eq
    (mapsTo_wittFrobeniusGL_iwahori r hh.2) fun i j hij ↦ hD i j fun hz ↦ hij (by
      rw [wittFrobeniusGL_apply, h0 i j hz, map_zero])
  refine ⟨h, hh, hhD, _, mul_mem (mul_mem (inv_mem hh) hx) hc, ?_⟩
  rw [twistedConjugate_apply]
  group

end Reduction

section Generic

/-- The bound for the lower estimate of the dimension. The matrix `D` has algebraically independent
entries at the positions in `U` and satisfies `C J' = J D`, where `J` is invertible, the entries of
`J'` are powers of entries of `J`, and the entries of `C` belong to the subfield `K`. If `J`
vanishes outside `T`, then the entries of `D` generate a field of transcendence degree at most
`trdeg(K/k) + |T|`. -/
private theorem card_le_toENat_trdeg_add {k : Type*} {K N : Type w} [Field k] [Field K]
    [Field N] [Algebra k K] [Algebra k N] [Algebra K N] [IsScalarTower k K N]
    {T U : Finset (Fin n × Fin n)}
    {J D : Matrix (Fin n) (Fin n) N} (hJ : ∀ i j, J i j ≠ 0 → (i, j) ∈ T) (hdet : IsUnit J.det)
    (hD : AlgebraicIndependent k fun q : U ↦ D q.val.1 q.val.2) {C : Matrix (Fin n) (Fin n) K}
    {e : Fin n → Fin n} {m : ℕ}
    (h : C.map (algebraMap K N) * (J.map (· ^ m)).submatrix e e = J * D) :
    (U.card : ℕ∞) ≤ (Algebra.trdeg k K).toENat + T.card := by
  classical
  let S : Finset N := T.image fun q ↦ J q.1 q.2
  let A := IntermediateField.adjoin K (S : Set N)
  have hJA (i j) : J i j ∈ A := by
    by_cases hij : J i j = 0
    · exact hij ▸ zero_mem A
    · exact IntermediateField.subset_adjoin K _
        (Finset.mem_image.2 ⟨(i, j), hJ i j hij, rfl⟩)
  have hM (i j) : (C.map (algebraMap K N) * (J.map (· ^ m)).submatrix e e) i j ∈ A := by
    rw [Matrix.mul_apply]
    exact sum_mem fun a _ ↦ mul_mem (A.algebraMap_mem (C i a)) (pow_mem (hJA _ _) m)
  have hDA (i j) : D i j ∈ A := by
    let J' : Matrix (Fin n) (Fin n) A := .of fun i j ↦ ⟨J i j, hJA i j⟩
    have hJ' : J⁻¹ = J'⁻¹.map (algebraMap A N) := (Matrix.map_nonsing_inv (algebraMap A N) J').symm
    rw [← Matrix.nonsing_inv_mul_cancel_left J D hdet, ← h, hJ', Matrix.mul_apply]
    exact sum_mem fun a _ ↦ mul_mem (J'⁻¹ i a).property (hM a j)
  have : IsScalarTower k A N := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k K A, ← IsScalarTower.algebraMap_apply K A N,
      ← IsScalarTower.algebraMap_apply k K N]
  have hD' : AlgebraicIndependent k fun q : U ↦ (⟨D q.val.1 q.val.2, hDA _ _⟩ : A) :=
    .of_comp (IsScalarTower.toAlgHom k A N) hD
  have h₁ : (U.card : ℕ∞) ≤ (Algebra.trdeg k A).toENat := by
    simpa using OrderHomClass.mono Cardinal.toENat hD'.lift_cardinalMk_le_trdeg
  have h₂ : (Algebra.trdeg K A).toENat ≤ T.card := by
    refine (OrderHomClass.mono Cardinal.toENat (trdeg_adjoin_le (S : Set N))).trans ?_
    rw [Finset.coe_sort_coe, Cardinal.mk_coe_finset, map_natCast]
    exact_mod_cast Finset.card_image_le
  rw [← trdeg_add_eq k K (A := A), map_add] at h₁
  exact h₁.trans (add_le_add_right h₂ _)

end Generic

section Points

variable {k : Type u} [CommRing k] {b : GL (Fin n) (Localization.Away (p : WittVector p k))}

/-- The base change of an equation `g⁻¹ b σ(g) = l m_w` over `K` to `N`. -/
private theorem twistedConjugate_wittMapGL_eq_mul {K N : Type*} [Field K] [Field N] [Algebra k K]
    [Algebra k N] [Algebra K N] [IsScalarTower k K N] {g l : GL (Fin n) (𝕃 K)}
    (hg : (wittFrobeniusGL p _ r K).twistedConjugate (wittMapGL (k := k) K b) g =
      l * iwahoriWeylLift (ϖ K).unit w) :
    (wittFrobeniusGL p _ r N).twistedConjugate (wittMapGL (k := k) N b) (wittMapGL N g) =
      wittMapGL N l * iwahoriWeylLift (ϖ N).unit w := by
  rw [← wittMapGL_wittMapGL (S := K) N, twistedConjugate_wittMapGL, hg, map_mul,
    wittMapGL_iwahoriWeylLift]

private theorem inv_mul_mem {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
    {g g' : GL (Fin n) (𝕃 K)}
    (h : (fun i : Fin n ↦ g • standardChain (ϖ K) i) = fun i ↦ g' • standardChain (ϖ K) i) :
    g⁻¹ * g' ∈ I K := by
  rw [iwahori, (WittVector.irreducible p).maximalIdeal_eq]
  exact forall_smul_standardChain_eq_iff.1 (congrFun h)

variable (hr : r ≠ 0) (hy : Antitone y) (hy' : ∀ i j, y i - y j ≤ 1)
  (hw : ∀ i, y i + (w.left (w.right i)).toAdd = y (w.right i) + ν i)
  (hν : ∀ i, ν (w.right i) = ν i)

include hr hy hy' hw hν

/-- Every point of `X_w(b)` over an algebraically closed field is of the form `g L` with
`g⁻¹ b σ(g) ∈ (M ∩ I) m_w`. -/
private theorem exists_eq_smul_standardChain {K : Type w} [Field K] [CharP K p] [PerfectRing K p]
    [IsAlgClosed K] [Algebra k K]
    {hK : CommAlgCat.isPerfectFpAlgebra p (.of k K)}
    {Λ : Fin n → ProjectiveLattice (𝕎 K) (𝕃 K) (Fin n → 𝕃 K)}
    (hΛ : Λ ∈ (wittIwahoriLocus r b w).obj ⟨.of k K, hK⟩) :
    ∃ g, ∃ l ∈ leviSubgroup ν (𝕃 K) ⊓ I K, (wittFrobeniusGL p _ r K).twistedConjugate
      (wittMapGL (k := k) K b) g = l * iwahoriWeylLift (ϖ K).unit w ∧
        Λ = fun i ↦ g • standardChain (ϖ K) i := by
  let := IsFractionRing.toField (𝕎 K) (K := 𝕃 K)
  obtain ⟨g, hg⟩ := isStandardChain_iff.1 <|
    mem_wittFlags_field_iff.1 (wittIwahoriLocus_le_wittFlags r b w _ hΛ)
  obtain rfl := funext hg
  rw [smul_standardChain_mem_wittIwahoriLocus_iff, mk_mem_affineDeligneLusztigPoints_iff _
    (mapsTo_wittFrobeniusGL_iwahori r)] at hΛ
  obtain ⟨h, hh, l, hl, htc⟩ := exists_twistedConjugate_eq_mul_iwahoriWeylLift_of_forall_ite_le
    (ν := ν) (Localization.awayNatCastMap_algebraMap p _) hr (residue_frobenius_pow r)
    (WittVector.irreducible p) (map_natCast _ p) (IsUnit.unit_spec _)
    (fun i j ↦ by rw [hν, hν]) (fun _ _ ↦ ite_lt_le_ite_add_sub_of_lt hy hy' hw) hΛ
  rw [← wittFrobeniusGL_def, twistedConjugate_twistedConjugate] at htc
  refine ⟨g * h, l, hl, htc, funext <| forall_smul_standardChain_eq_iff.2 ?_⟩
  rwa [inv_mul_cancel_left, ← (WittVector.irreducible p).maximalIdeal_eq]

omit [CommRing k] in
/-- All elements of `I m_w` are `σ`-conjugate to `m_w` over an algebraically closed field. -/
private theorem mk_mul_iwahoriWeylLift {K : Type*} [Field K] [CharP K p] [IsAlgClosed K]
    {l : GL (Fin n) (𝕃 K)} (hl : l ∈ I K) :
    TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (l * iwahoriWeylLift (ϖ K).unit w) =
      .mk _ (iwahoriWeylLift (ϖ K).unit w) := by
  let := IsFractionRing.toField (𝕎 K) (K := 𝕃 K)
  rw [wittFrobeniusGL_def]
  exact mk_eq_mk_iwahoriWeylLift_of_minimalDisplacement
    (Localization.awayNatCastMap_algebraMap p _) hr (residue_frobenius_pow r)
    (WittVector.irreducible p) (map_natCast _ p) (IsUnit.unit_spec _) hy hy' hw hν
    (DoubleCoset.mem_doubleCoset.2 ⟨l, hl, 1, one_mem _, (mul_one _).symm⟩)

/-- **Nonemptiness of `X_w(b)` for elements of minimal displacement.** Let `σ` be the `r`-th power
of the Frobenius, `r ≠ 0`, and let `w` move a point `y` of the closed fundamental alcove by a vector
`ν` fixed by the linear part of `w`. The locus `X_w(b)` has a point over a given algebraically
closed field `K` if and only if `b` and the monomial lift `m_w` are `σ`-conjugate in
`GL_n(W(K)[1/p])`. -/
theorem nonempty_wittIwahoriLocus_obj_iff_of_minimalDisplacement {K : Type w} [Field K]
    [IsAlgClosed K] [Algebra k K] {hK : CommAlgCat.isPerfectFpAlgebra p (.of k K)} :
    ((wittIwahoriLocus r b w).obj ⟨.of k K, hK⟩).Nonempty ↔
      TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL K b) =
        .mk _ (iwahoriWeylLift (ϖ K).unit w) := by
  have := hK.perfectRing
  have : CharP K p := hK.charP_of_nontrivial
  refine ⟨fun ⟨Λ, hΛ⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨g, l, hl, hg, -⟩ := exists_eq_smul_standardChain hr hy hy' hw hν hΛ
    exact (TwistedConjClasses.mk_eq_mk_iff_exists_twistedConjugate_eq.2 ⟨g, hg⟩).trans
      (mk_mul_iwahoriWeylLift hr hy hy' hw hν hl.2)
  · obtain ⟨g, hg⟩ := TwistedConjClasses.mk_eq_mk_iff_exists_twistedConjugate_eq.1 h
    exact ⟨_, smul_standardChain_mem_wittIwahoriLocus_of_twistedConjugate_eq hg⟩

end Points

section Dimension

variable {k : Type u} [Field k] {b : GL (Fin n) (Localization.Away (p : WittVector p k))}
  (hr : r ≠ 0) (hy : Antitone y) (hy' : ∀ i j, y i - y j ≤ 1)
  (hw : ∀ i, y i + (w.left (w.right i)).toAdd = y (w.right i) + ν i)
  (hν : ∀ i, ν (w.right i) = ν i)

include hr hy hy' hw hν

/-- Let `g⁻¹ b σ(g) ∈ (M ∩ I) m_w` over an algebraically closed field `N`. Then `g` is defined over
an algebraically closed subfield `E` of transcendence degree at most `|borelPairs y ν|` over `k`, up
to an element of the Iwahori subgroup with reduction `1`. -/
private theorem exists_intermediateField_twistedConjugate_eq {N : Type w} [Field N] [IsAlgClosed N]
    [CharP N p] [Algebra k N] {g l : GL (Fin n) (𝕃 N)} (hl : l ∈ leviSubgroup ν (𝕃 N) ⊓ I N)
    (hg : (wittFrobeniusGL p _ r N).twistedConjugate (wittMapGL (k := k) N b) g =
      l * iwahoriWeylLift (ϖ N).unit w) :
    ∃ (E : IntermediateField k N) (_ : IsAlgClosed E) (_ : CharP E p),
      Algebra.trdeg k E ≤ (borelPairs y ν).card ∧ ∃ gE : GL (Fin n) (𝕃 E), (∃ l' ∈ I E,
        (wittFrobeniusGL p _ r E).twistedConjugate (wittMapGL (k := k) E b) gE =
          l' * iwahoriWeylLift (ϖ E).unit w) ∧
      g⁻¹ * wittMapGL N gE ∈ I N ∧ Red y ν (g⁻¹ * wittMapGL N gE) 1 := by
  classical
  obtain ⟨C, hC, hCd⟩ := exists_red (y := y) (ν := ν) hl.2
  let S : Finset N := (borelPairs y ν).image fun q ↦ C q.1 q.2
  let E := IntermediateField.algebraicClosureAdjoin k (S : Set N)
  have : CharP E p := (algebraMap E N).charP (algebraMap E N).injective p
  have h0 (i j) (hij : (i, j) ∉ borelPairs y ν) : C i j = 0 :=
    (residueFieldEquiv p N).symm.map_eq_zero_iff.1 (hC.apply_eq_zero hij)
  have hCE (i j) : C i j ∈ E := by
    by_cases hij : (i, j) ∈ borelPairs y ν
    · exact IntermediateField.subset_algebraicClosureAdjoin k _
        (Finset.mem_image_of_mem (fun q : Fin n × Fin n ↦ C q.1 q.2) hij)
    · rw [h0 i j hij]
      exact zero_mem E
  -- lift the reduction to an element `l'` over `E`
  obtain ⟨l', hl', hl'C, -⟩ := exists_mem_red (y := y) (ν := ν) (K := E)
    (C := .of fun i j ↦ ⟨C i j, hCE i j⟩) (fun i j hij ↦ Subtype.ext (h0 i j hij))
    fun i h ↦ hCd i (congrArg Subtype.val h)
  obtain ⟨i, hi, hi1, hli⟩ := exists_twistedConjugate_eq_of_red hy hy' hw hν hr hl
    (mapsTo_wittMapGL_leviSubgroup_inf_iwahori N ν hl') hC hl'C.map
  rw [← hg, twistedConjugate_twistedConjugate, ← wittMapGL_iwahoriWeylLift E N, ← map_mul,
    ← wittMapGL_wittMapGL (S := E) N] at hli
  obtain ⟨gE, hgE⟩ := mem_range_wittMapGL_of_twistedConjugate_eq hr N hli
  refine ⟨E, inferInstance, inferInstance, ?_, gE, ⟨l', hl'.2, wittMapGL_injective N ?_⟩, ?_⟩
  · refine (IntermediateField.trdeg_algebraicClosureAdjoin_le _).trans ?_
    rw [Finset.coe_sort_coe, Cardinal.mk_coe_finset]
    exact_mod_cast Finset.card_image_le
  · rw [← hli, ← hgE, twistedConjugate_wittMapGL]
  · rw [hgE, inv_mul_cancel_left]
    exact ⟨hi, hi1⟩

omit hr hy hy' hw hν in
/-- The second step of the upper bound. Let `F` be a field between `K` and `N` which contains the
image of `E`. If the element `g₀⁻¹ gE` over `F` has a generic reduction over `N`, then the entries
of this reduction belong to `F`, so the transcendence degree of `F` over `K` is at least their
number. -/
private theorem card_le_toENat_trdeg_of_comp_map_eq {K E N : Type w} [Field K] [Field E] [Field N]
    [CharP N p] [PerfectRing N p] [Algebra k K] [Algebra k E] [Algebra K N] [Algebra E N]
    {hE : CommAlgCat.isPerfectFpAlgebra p (.of k E)}
    {hN : CommAlgCat.isPerfectFpAlgebra p (.of K N)}
    {F : PerfectFpAlgCat.{w} p K} (hF : IsField F.obj) {ι : F ⟶ ⟨.of K N, hN⟩}
    {χ : (⟨.of k E, hE⟩ : PerfectFpAlgCat.{w} p k) ⟶
      (perfectRestrictScalars (algebraMap k K)).obj F}
    {ψ : (⟨.of k E, hE⟩ : PerfectFpAlgCat.{w} p k) ⟶
      (perfectRestrictScalars (algebraMap k K)).obj ⟨.of K N, hN⟩}
    (hχ : χ ≫ (perfectRestrictScalars (algebraMap k K)).map ι = ψ)
    (hψ : ∀ a : E, ψ.hom.hom a = algebraMap E N a) {T : Finset (Fin n × Fin n)}
    {D : Matrix (Fin n) (Fin n) N} (hD : AlgebraicIndependent K fun q : T ↦ D q.val.1 q.val.2)
    {g₀ : GL (Fin n) (𝕃 K)} {gE : GL (Fin n) (𝕃 E)}
    (h : Red y ν ((wittMapGL N g₀)⁻¹ * wittMapGL N gE) D) :
    (T.card : ℕ∞) ≤ (Algebra.trdeg K F.obj).toENat := by
  obtain ⟨F, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hF
  let : Algebra F N := (ι.hom.hom : F →+* N).toAlgebra
  let : Algebra E F := χ.hom.hom.toRingHom.toAlgebra
  have : IsScalarTower K F N := .of_algebraMap_eq fun a ↦ (ι.hom.hom.commutes a).symm
  -- restriction of scalars does not change the map of rings which underlies `ι`
  have hχ' (a : E) : ψ.hom.hom a = ι.hom.hom (χ.hom.hom a) := by
    rw [← hχ, ObjectProperty.FullSubcategory.comp_hom, CommAlgCat.hom_comp, AlgHom.comp_apply]
    exact CommAlgCat.restrictScalarsMap_hom_apply (algebraMap k K) ι.hom _
  have : IsScalarTower E F N := .of_algebraMap_eq fun a ↦ (hψ a).symm.trans (hχ' a)
  obtain ⟨D', rfl⟩ := Red.exists_map_eq (K := F) (N := N) (y := y) (ν := ν)
    (g := (wittMapGL F g₀)⁻¹ * wittMapGL F gE) (D := D) (by
      rwa [map_mul, map_inv, wittMapGL_wittMapGL, wittMapGL_wittMapGL])
  have hD' : AlgebraicIndependent K fun q : T ↦ D' q.val.1 q.val.2 :=
    .of_comp (IsScalarTower.toAlgHom K F N) hD
  simpa using OrderHomClass.mono Cardinal.toENat hD'.lift_cardinalMk_le_trdeg

/-- **Upper bound.** The transcendence degree of every point of `X_w(b)`, increased by the number of
the pairs in `borelPairs y ν` which stay in this set under the linear part of `w`, is at most the
cardinality of `borelPairs y ν`. -/
private theorem trdeg_add_card_le (x : pointSet (wittIwahoriLocus.{w} r b w).toFunctor) :
    x.trdeg + ({q ∈ borelPairs y ν | (w.right q.1, w.right q.2) ∈ borelPairs y ν}.card : ℕ∞) ≤
      (borelPairs y ν).card := by
  obtain ⟨K, _, _, _, hK, ⟨Λ, hΛ⟩, rfl, -⟩ := x.exists_isAlgClosed_mk_eq_toENat_trdeg_eq
  have := hK.perfectRing
  have : CharP K p := hK.charP_of_nontrivial
  obtain ⟨g₀, l₀, hl₀, hg₀, rfl⟩ := exists_eq_smul_standardChain hr hy hy' hw hν hΛ
  set T := {q ∈ borelPairs y ν | (w.right q.1, w.right q.2) ∈ borelPairs y ν} with hT
  -- a generic matrix `D` with entries at the positions of `T`, over an extension field `N`
  obtain ⟨N, _, _, _, D, hDi, hD⟩ :=
    exists_isAlgClosed_matrix_algebraicIndependent K (T : Set (Fin n × Fin n))
  let : Algebra k N := .compHom N (algebraMap k K)
  have : IsScalarTower k K N := .of_algebraMap_eq' rfl
  have : CharP N p := charP_of_injective_algebraMap (algebraMap K N).injective p
  obtain ⟨h, hh, hhD, l, hl, hlh⟩ := exists_twistedConjugate_mul_eq (r := r) hw hν
    (mapsTo_wittMapGL_leviSubgroup_inf_iwahori N ν hl₀) (D := D) (fun i ↦ (hD i i).2 (by simp [hT]))
    fun i j hij ↦ Finset.mem_filter.1 ((hD i j).1 hij)
  rw [← twistedConjugate_wittMapGL_eq_mul hg₀, twistedConjugate_twistedConjugate] at hlh
  obtain ⟨E, _, _, hEtr, gE, ⟨l', hl', hgE⟩, hmem, hone⟩ :=
    exists_intermediateField_twistedConjugate_eq hr hy hy' hw hν hl hlh
  -- the two representatives of the point agree over `N`
  let N' : PerfectFpAlgCat.{w} p K := ⟨.of K N, CommAlgCat.isPerfectFpAlgebra_of_perfectRing K N⟩
  let E' : PerfectFpAlgCat.{w} p k := ⟨.of k E, CommAlgCat.isPerfectFpAlgebra_of_perfectRing k E⟩
  let ψ : E' ⟶ (perfectRestrictScalars (algebraMap k K)).obj N' :=
    ObjectProperty.homMk (CommAlgCat.ofHom E.val : CommAlgCat.of k E ⟶ .of k N)
  -- the ring homomorphism which underlies `ψ` is the inclusion of `E`
  have hψ : RingHomClass.toRingHom ψ.hom.hom = algebraMap E N := rfl
  have h₁ : ((wittIwahoriLocus.{w} r b w).toFunctor.map
      (perfectStructureMap (S := ⟨.of k K, hK⟩) N') ⟨_, hΛ⟩).val =
        fun i ↦ wittMapGL N g₀ • standardChain (ϖ N) i := by
    rw [Subfunctor.toFunctor_map_val]
    exact pi_map_perfectStructureMap_smul_standardChain (S := ⟨.of k K, hK⟩) N' g₀
  -- by definition, the codomain of `ψ` is `N` with its structure of a `k`-algebra
  have h₂ : ((wittIwahoriLocus.{w} r b w).toFunctor.map ψ
      ⟨_, smul_standardChain_mem_wittIwahoriLocus_of_twistedConjugate_eq_mul hl' hgE⟩).val =
        fun i ↦ wittMapGL N gE • standardChain (ϖ N) i :=
    wittIwahoriLocus_toFunctor_map_smul_standardChain (S := E')
      (T := ⟨.of k N, CommAlgCat.isPerfectFpAlgebra_of_perfectRing k N⟩) hψ _
  have h₃ : (wittMapGL N g₀)⁻¹ * wittMapGL N gE ∈ I N := by
    simpa [mul_assoc] using mul_mem hh.2 hmem
  rw [iwahori, (WittVector.irreducible p).maximalIdeal_eq] at h₃
  have heq := Subtype.ext
    (h₁.trans (.trans (funext (forall_smul_standardChain_eq_iff.2 h₃)) h₂.symm))
  obtain ⟨F, hF, ι, χ, hχ, hle⟩ := (preservesFieldIntersections_wittIwahoriLocus r b
    w).exists_comp_map_eq_and_trdeg_add_le (Field.toIsField E) (Field.toIsField N) heq
  refine (add_le_add_right ?_ _).trans (hle.trans ?_)
  · refine card_le_toENat_trdeg_of_comp_map_eq (y := y) (ν := ν) (g₀ := g₀) (gE := gE) hF hχ
      (RingHom.congr_fun hψ) hDi ?_
    simpa [mul_assoc] using hhD.mul_of_one hy hy' hh.1 hone
  · simpa using OrderHomClass.mono Cardinal.toENat hEtr

/-- If `b` is `σ`-conjugate to the lift of `w` over `K`, then it is `σ`-conjugate to every element
of `I m_w` over every algebraically closed extension field `K'` of `K`. -/
private theorem exists_twistedConjugate_wittMapGL_eq {K K' : Type*} [Field K] [Field K']
    [IsAlgClosed K'] [CharP K' p] [Algebra k K] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K']
    (hb : TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL (k := k) K b) =
      .mk _ (iwahoriWeylLift (ϖ K).unit w)) {l : GL (Fin n) (𝕃 K')} (hl : l ∈ I K') :
    ∃ g, (wittFrobeniusGL p _ r K').twistedConjugate (wittMapGL (k := k) K' b) g =
      l * iwahoriWeylLift (ϖ K').unit w := by
  have h := congrArg (TwistedConjClasses.map (wittMapGL K')
    (MonoidHom.ext (wittMapGL_wittFrobeniusGL K' r))) hb
  rw [TwistedConjClasses.map_mk, TwistedConjClasses.map_mk, wittMapGL_wittMapGL,
    wittMapGL_iwahoriWeylLift] at h
  exact TwistedConjClasses.mk_eq_mk_iff_exists_twistedConjugate_eq.1
    (h.trans (mk_mul_iwahoriWeylLift hr hy hy' hw hν hl).symm)

/-- **Lower bound.** If `b` is `σ`-conjugate to the lift of `w` over an algebraically closed field,
then some point of `X_w(b)` has transcendence degree at least the number of the pairs in
`borelPairs y ν` which leave this set under the linear part of `w`. The point is `g L` with
`g⁻¹ b σ(g) = l m_w`, where the reduction of `l` is generic. -/
private theorem exists_card_le_trdeg_add (K : Type w) [Field K] [Algebra k K]
    [CharP K p] (hb : TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL (k := k) K b) =
      .mk _ (iwahoriWeylLift (ϖ K).unit w)) :
    ∃ x : pointSet (wittIwahoriLocus.{w} r b w).toFunctor, ((borelPairs y ν).card : ℕ∞) ≤
      x.trdeg + {q ∈ borelPairs y ν | (w.right q.1, w.right q.2) ∈ borelPairs y ν}.card := by
  -- an element `l` with generic reduction `D`, over an extension field `K'`
  obtain ⟨K', _, _, _, D, hDi, hD⟩ :=
    exists_isAlgClosed_matrix_algebraicIndependent K (borelPairs y ν : Set (Fin n × Fin n))
  let : Algebra k K' := ((algebraMap K K').comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K K' := .of_algebraMap_eq' rfl
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap K K').injective p
  obtain ⟨l, hl, hlD, -⟩ := exists_mem_red (y := y) (ν := ν) (C := D)
    (fun i j hij ↦ not_not.1 ((hD i j).not.2 hij)) fun i ↦ (hD i i).2 (mk_self_mem_borelPairs i)
  obtain ⟨g, hg⟩ := exists_twistedConjugate_wittMapGL_eq hr hy hy' hw hν hb hl.2
  let z : (wittIwahoriLocus.{w} r b w).toFunctor.obj
      ⟨.of k K', CommAlgCat.isPerfectFpAlgebra_of_perfectRing k K'⟩ :=
    ⟨_, smul_standardChain_mem_wittIwahoriLocus_of_twistedConjugate_eq_mul hl.2 hg⟩
  refine ⟨pointSet.mk (Field.toIsField K') z, ?_⟩
  -- a representative of the point over a field `K₁` of minimal transcendence degree
  obtain ⟨K₁, _, _, _, hK₁, ⟨Λ, hΛ⟩, hx, htr⟩ :=
    (pointSet.mk (Field.toIsField K') z).exists_isAlgClosed_mk_eq_toENat_trdeg_eq
  rw [← htr]
  have := hK₁.perfectRing
  have : CharP K₁ p := hK₁.charP_of_nontrivial
  obtain ⟨g₀, l₀, hl₀, hg₀, rfl⟩ := exists_eq_smul_standardChain hr hy hy' hw hν hΛ
  obtain ⟨N, hN, φ, ψ, h⟩ := pointSet.mk_eq_mk_iff.1 hx
  obtain ⟨N, _, _, _, _, hN', rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hN
  let : Algebra K₁ N := (φ.hom.hom : K₁ →+* N).toAlgebra
  let : Algebra K' N := (ψ.hom.hom : K' →+* N).toAlgebra
  have : IsScalarTower k K₁ N := .of_algebraMap_eq fun a ↦ (φ.hom.hom.commutes a).symm
  have : IsScalarTower k K' N := .of_algebraMap_eq fun a ↦ (ψ.hom.hom.commutes a).symm
  replace h := congrArg Subtype.val h
  rw [wittIwahoriLocus_toFunctor_map_smul_standardChain rfl,
    wittIwahoriLocus_toFunctor_map_smul_standardChain rfl] at h
  have hj := inv_mul_mem h
  obtain ⟨C₀, hC₀, -⟩ := exists_red (y := y) (ν := ν) hl₀.2
  obtain ⟨J, hJ, hJd⟩ := exists_red (y := y) (ν := ν) hj
  have htc : (wittFrobeniusGL p _ r N).twistedConjugate
      (wittMapGL N l₀ * iwahoriWeylLift (ϖ N).unit w) ((wittMapGL N g₀)⁻¹ * wittMapGL N g) =
        wittMapGL N l * iwahoriWeylLift (ϖ N).unit w := by
    rw [← twistedConjugate_wittMapGL_eq_mul hg₀, ← twistedConjugate_wittMapGL_eq_mul hg,
      twistedConjugate_twistedConjugate, mul_inv_cancel_left]
  obtain ⟨hJT, hrel⟩ := mul_eq_mul_of_red hy hy' hw hν
    (mapsTo_wittMapGL_leviSubgroup_inf_iwahori N ν hl₀)
    (mapsTo_wittMapGL_leviSubgroup_inf_iwahori N ν hl) hj
    hC₀.map hlD.map hJ htc
  refine card_le_toENat_trdeg_add (fun i j hij ↦ Finset.mem_filter.2 (hJT i j hij))
    (hJ.isUnit_det hJd) ?_ hrel
  exact (hDi.restrictScalars (algebraMap k K).injective).map' (f := IsScalarTower.toAlgHom k K' N)
    (algebraMap K' N).injective

omit hr hy hy' hw hν in
private theorem card_add_card_eq :
    {q ∈ borelPairs y ν | (w.right q.1, w.right q.2) ∉ borelPairs y ν}.card +
      {q ∈ borelPairs y ν | (w.right q.1, w.right q.2) ∈ borelPairs y ν}.card =
        (borelPairs y ν).card := by
  rw [add_comm, Finset.card_filter_add_card_filter_not]

/-- **Upper bound for the dimension.** Let `b ∈ GL_n(W(k)[1/p])` for a field `k`, let `σ` be the
`r`-th power of the Frobenius, `r ≠ 0`, and let `w` move a point `y` of the closed fundamental
alcove by a vector `ν` fixed by the linear part `τ` of `w`. Then the dimension of `X_w(b)` is at
most the number of the pairs in `borelPairs y ν` which `τ` does not map into this set. -/
theorem dimension_wittIwahoriLocus_le_of_minimalDisplacement :
    dimension (wittIwahoriLocus.{w} r b w).toFunctor ≤
      ({q ∈ borelPairs y ν | (w.right q.1, w.right q.2) ∉ borelPairs y ν}.card : ℕ) := by
  refine dimension_le_iff.2 fun x ↦ WithBot.coe_le_coe.2 ?_
  have h := trdeg_add_card_le hr hy hy' hw hν x
  rw [← card_add_card_eq (w := w), Nat.cast_add] at h
  exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).1 h

private theorem dimension_wittIwahoriLocus_nonneg_iff (K : Type w) [Field K] [IsAlgClosed K]
    [Algebra k K] [CharP K p] : 0 ≤ dimension (wittIwahoriLocus.{w} r b w).toFunctor ↔
      TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL (k := k) K b) =
        .mk _ (iwahoriWeylLift (ϖ K).unit w) :=
  dimension_wittIwahoriLocus_nonneg_iff_of_forall_nonempty_iff
    (fun _ _ _ _ _ ↦ nonempty_wittIwahoriLocus_obj_iff_of_minimalDisplacement hr hy hy' hw hν) K

/-- **The dimension of `X_w(b)` for elements of minimal displacement.** Let `b ∈ GL_n(W(k)[1/p])`
for a field `k`, let `σ` be the `r`-th power of the Frobenius, `r ≠ 0`, and let `w` move a point `y`
of the closed fundamental alcove by a vector `ν` fixed by the linear part `τ` of `w`. Let `K` be any
algebraically closed extension field of `k` of characteristic `p`. The dimension of `X_w(b)` is the
number of the pairs in `borelPairs y ν` which `τ` does not map into this set if and only if `b` and
the monomial lift `m_w` are `σ`-conjugate in `GL_n(W(K)[1/p])`. -/
theorem dimension_wittIwahoriLocus_eq_card_iff_of_minimalDisplacement (K : Type w) [Field K]
    [IsAlgClosed K] [Algebra k K] [CharP K p] :
    dimension (wittIwahoriLocus.{w} r b w).toFunctor =
        ({q ∈ borelPairs y ν | (w.right q.1, w.right q.2) ∉ borelPairs y ν}.card : ℕ) ↔
      TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL K b) =
        .mk _ (iwahoriWeylLift (ϖ K).unit w) := by
  refine ⟨fun h ↦ (dimension_wittIwahoriLocus_nonneg_iff hr hy hy' hw hν K).1 ?_, fun h ↦
    (dimension_wittIwahoriLocus_le_of_minimalDisplacement hr hy hy' hw hν).antisymm ?_⟩
  · rw [h]
    exact Nat.cast_nonneg _
  · obtain ⟨x, hx⟩ := exists_card_le_trdeg_add hr hy hy' hw hν K h
    refine le_trans (WithBot.coe_le_coe.2 ?_) (trdeg_le_dimension x)
    rw [← card_add_card_eq (w := w), Nat.cast_add] at hx
    exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).1 hx

/-- **Emptiness of `X_w(b)` for elements of minimal displacement.** Let `b ∈ GL_n(W(k)[1/p])` for a
field `k`, let `σ` be the `r`-th power of the Frobenius, `r ≠ 0`, and let `w` move a point `y` of
the closed fundamental alcove by a vector `ν` fixed by the linear part of `w`. Let `K` be any
algebraically closed extension field of `k` of characteristic `p`. Then `dim X_w(b) = ⊥`, that is
`X_w(b)` has no points over perfect fields, if and only if `b` and `m_w` are not `σ`-conjugate in
`GL_n(W(K)[1/p])`. -/
theorem dimension_wittIwahoriLocus_eq_bot_iff_of_minimalDisplacement (K : Type w) [Field K]
    [IsAlgClosed K] [Algebra k K] [CharP K p] :
    dimension (wittIwahoriLocus.{w} r b w).toFunctor = ⊥ ↔
      TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL K b) ≠
        .mk _ (iwahoriWeylLift (ϖ K).unit w) := by
  rw [ne_eq, ← dimension_wittIwahoriLocus_nonneg_iff hr hy hy' hw hν K, not_le,
    WithBot.lt_zero_iff_eq_bot]

end Dimension

section Length

variable {n r : ℕ} (hr : r ≠ 0)
  [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
  {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
  {y ν : Fin (n + 1) → ℚ} {k : Type u} [Field k]
  {b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k))}

include hr

/-- **The dimension formula for elements of minimal displacement.** Let `b ∈ GL_(n+1)(W(k)[1/p])`
for a field `k`, let `σ` be the `r`-th power of the Frobenius, `r ≠ 0`, and let `w` move a point `y`
of the closed fundamental alcove by a vector `ν` fixed by the linear part of `w`. Let `b` be
`σ`-conjugate to the monomial lift `m_w` over an algebraically closed extension field `K` of `k` of
characteristic `p`. Then `dim X_w(b) = ℓ(w) - ⟨2ρ, ν_w⟩`, where `ν_w` is the dominant Newton point
of `w` and `2ρ` is the sum of the positive roots. -/
theorem exists_dimension_wittIwahoriLocus_eq_of_minimalDisplacement (hy : Antitone y)
    (hy' : ∀ i j, y i - y j ≤ 1)
    (hw : ∀ i, y i + (w.left (w.right i)).toAdd = y (w.right i) + ν i)
    (hν : ∀ i, ν (w.right i) = ν i) (K : Type w) [Field K] [IsAlgClosed K] [Algebra k K]
    [CharP K p] (hb : TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL K b) =
      .mk _ (iwahoriWeylLift (ϖ K).unit w)) :
    ∃ d : ℕ, dimension (wittIwahoriLocus.{w} r b w).toFunctor = d ∧
      (d : ℚ) = (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv _ w) -
        ((diagonalRootDatum.{v} (n + 1)).baseChange ℚ).toLinearMap
          (twoWeylVector ((diagonalRootDatum.{v} (n + 1)).baseChange ℚ)
            ((diagonalRootBase.{v} n).baseChange ℚ))
          ((diagonalRootBase.{v} n).dominantNewtonPoint (.id _)
            (diagonalExtendedAffineWeylGroupMulEquiv _ w)) :=
  ⟨_, (dimension_wittIwahoriLocus_eq_card_iff_of_minimalDisplacement hr hy hy' hw hν K).2 hb, by
    rw [iwahoriWeylLength_eq_card_add_toLinearMap_dominantNewtonPoint hy hy' hw hν,
      add_sub_cancel_right]⟩

/-- **The dimension for elements which fix a point of the fundamental alcove.** Let
`b ∈ GL_(n+1)(W(k)[1/p])` for a field `k`, let `σ` be the `r`-th power of the Frobenius, `r ≠ 0`,
and let `w` fix a point `y` of the closed fundamental alcove. Let `K` be any algebraically closed
extension field of `k` of characteristic `p`. Then `dim X_w(b) = ℓ(w)` if and only if `b` is
`σ`-conjugate to `1` in `GL_(n+1)(W(K)[1/p])`. -/
theorem dimension_wittIwahoriLocus_eq_iwahoriWeylLength_iff_of_fixedPoint (hy : Antitone y)
    (hy' : ∀ i j, y i - y j ≤ 1) (hw : ∀ i, y i + (w.left (w.right i)).toAdd = y (w.right i))
    (K : Type w) [Field K] [IsAlgClosed K] [Algebra k K] [CharP K p] :
    dimension (wittIwahoriLocus.{w} r b w).toFunctor =
        ((diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv _ w) : ℕ) ↔
      TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL K b) = .mk _ 1 := by
  have hw' (i) : y i + (w.left (w.right i)).toAdd = y (w.right i) + (0 : Fin (n + 1) → ℚ) i := by
    simpa using hw i
  have hl := iwahoriWeylLength_eq_card_add_sum.{v} hy hy' hw' (by simp)
  simp only [Pi.zero_apply, sub_self, max_self, Finset.sum_const_zero, add_zero, Nat.cast_inj] at hl
  rw [hl, dimension_wittIwahoriLocus_eq_card_iff_of_minimalDisplacement hr hy hy' hw' (by simp) K]
  let := IsFractionRing.toField (𝕎 K) (K := 𝕃 K)
  rw [wittFrobeniusGL_def, ← affineDeligneLusztigPoints_nonempty_iff_of_minimalDisplacement
      (Localization.awayNatCastMap_algebraMap p _) hr (residue_frobenius_pow r)
      (WittVector.irreducible p) (map_natCast _ p) (IsUnit.unit_spec _) hy hy' hw' (by simp),
    affineDeligneLusztigPoints_nonempty_iff_mk_eq_mk_one_of_fixedPoint
      (Localization.awayNatCastMap_algebraMap p _) hr (residue_frobenius_pow r)
      (WittVector.irreducible p) (map_natCast _ p) (IsUnit.unit_spec _) hy hy' hw]

/-- **Permutations.** Let `k` be a field of characteristic `p` and let `σ` be the `r`-th power of
the Frobenius, `r ≠ 0`. Then `dim X_τ(1) = ℓ(τ)` for every permutation `τ`. -/
theorem dimension_wittIwahoriLocus_one_inr [CharP k p] (τ : Perm (Fin (n + 1))) :
    dimension (wittIwahoriLocus.{u} r (1 : GL _ (Localization.Away (p : WittVector p k)))
      (.inr τ)).toFunctor = ((diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv _ (.inr τ)) : ℕ) := by
  have := charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p
  rw [dimension_wittIwahoriLocus_eq_iwahoriWeylLength_iff_of_fixedPoint hr (y := 0)
    antitone_const (by simp) (by simp) (AlgebraicClosure k), map_one]

end Length

end TauCeti.ADLV
