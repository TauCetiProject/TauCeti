/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.DecentPoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Semilinear
public import TauCeti.RingTheory.Isocrystal.SlopeSpace.Basic
import Mathlib.RingTheory.Etale.Descent
import TauCeti.Algebra.AlgebraicGroup.DecentPoint.Newton.Criterion
import TauCeti.RingTheory.Isocrystal.SlopeSpace.Descent
import TauCeti.Topology.Algebra.PointTopology.Smooth.SeparablePoint

/-!
# Existence of decent representatives

Let `E` be a field and `L` an extension of `E` which is complete for a nontrivial absolute value,
with an automorphism `σ` over `E` which fixes `π ∈ Lˣ` and preserves a valuation `v` with `v π ≠ 1`.
Let `K` be a dense subfield of `L` that consists of the elements periodic under `σ` and contains the
elements of `L` separable over it. In the motivating case `E` is a nonarchimedean local field, `L`
is its completed maximal unramified extension, `σ` is the Frobenius, `π` is a uniformizer, and `K`
is the maximal unramified extension.

Let `G` be a smooth affine group over `E`, with coordinate ring `H`, and let `b ∈ G(L)` be such that
the slope spaces of `b σ` on `L ⊗ H` span. This file shows that `b` is `σ`-conjugate to a decent
point. The group need not be reductive or connected.

The proof uses no structure theory. The functions `x` on `G_L` with `(b σ) ^ r x = π ^ c • x` for
some `r > 0` and `c` span a `K`-algebra `B` with `L ⊗[K] B = L ⊗[E] H`, which is smooth over `K` by
descent. The unit of `G(L)` is an `L`-valued point of `B`. Since `K` is dense in `L`, there is also
an `L`-valued point of `B` with values separable over `K`, that is, periodic under `σ`. It
corresponds to a `g ∈ G(L)`. As the coordinate ring is finitely generated, there is a common period
`r` for finitely many generators in `B` and for the values of `g` at them, such that `r ν_b` is a
cocharacter. Then `g b σ(g)⁻¹` is decent of period `r`
(`TauCeti.isDecentPoint_mul_mul_mapValue_inv_of_forall_iterate_eq`).

The usual proof reduces to basic elements of Levi subgroups and uses Steinberg's theorem. The result
is due to Kottwitz for connected reductive groups over a `p`-adic field.

## Main results

* `TauCeti.exists_isDecentPoint_mul_mul_mapValue_inv`: `b` is `σ`-conjugate to a decent point.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.3.
* M. Rapoport, T. Zink, *Period Spaces for p-divisible Groups*, Annals of Mathematics Studies 141
  (1996), §1.7–1.9.
-/

public section

open TensorProduct WithConv TauCeti.SlopeProtorus

namespace TauCeti

variable {E L K H : Type*} [Field E] [NontriviallyNormedField L] [CompleteSpace L] [Algebra E L]
  [Field K] [Algebra K L] [CommRing H] [HopfAlgebra E H] [Algebra.Smooth E H]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

/-- There is a point `g ∈ G(L)` whose value at every function `x` with `(b σ) ^ r x = π ^ c • x` for
some `r > 0` and `c` is periodic under `σ`. -/
private theorem exists_forall_mem_periodicPts {σ : L →ₐ[E] L} {π : L} {b : WithConv (H →ₐ[E] L)}
    (hσπ : σ π = π) (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    (hK : Function.periodicPts σ ⊆ Set.range (algebraMap K L))
    (hsep : ∀ x : L, IsSeparable K x → x ∈ Function.periodicPts σ)
    (hd : DenseRange (algebraMap K L))
    (h : ⨆ q, (Comodule.semilinearEndOfPoint H σ b).slopeSpace π q = ⊤) :
    ∃ g : L ⊗[E] H →ₐ[L] L, ∀ (r : ℕ) (c : ℤ) (x : L ⊗[E] H), 0 < r →
      (Comodule.semilinearEndOfPoint H σ b)^[r] x = π ^ c • x → g x ∈ Function.periodicPts σ := by
  let Φ := Comodule.semilinearEndOfPoint H σ b
  have hΦ1 : Φ 1 = 1 := Comodule.isRightComoduleAlgebra_regular.semilinearEndOfPoint_one σ b
  have hΦmul (x y) : Φ (x * y) = Φ x * Φ y :=
    Comodule.isRightComoduleAlgebra_regular.semilinearEndOfPoint_mul σ b x y
  let S : Set (L ⊗[E] H) := {x | ∃ (r : ℕ) (c : ℤ), 0 < r ∧ Φ^[r] x = π ^ c • x}
  let B : Subalgebra K (L ⊗[E] H) := (Submodule.span K S).toSubalgebra
    (Submodule.subset_span ⟨1, 0, one_pos, by simpa using hΦ1⟩)
    fun _ _ ↦ LinearMap.mul_mem_span_setOf_iterate_eq hσπ hπ hΦmul
  have hB : IsBaseChange L B.val.toLinearMap :=
    LinearMap.isBaseChange_span_setOf_iterate_eq hσπ hv hπ hvπ hK h
  have : Algebra.IsPushout K L B (L ⊗[E] H) := ⟨hB⟩
  have : Algebra.Smooth L (L ⊗[K] B) := .of_equiv (Algebra.IsPushout.equiv K L B (L ⊗[E] H)).symm
  have : Algebra.Smooth K B := .of_smooth_tensorProduct_of_faithfullyFlat L
  obtain ⟨y, -, hy⟩ := PointTopology.exists_mem_forall_isSeparable_apply hd
    (x := ((Bialgebra.counitAlgHom L (L ⊗[E] H)).restrictScalars K).comp B.val) Filter.univ_mem
  have hcomm (a : L) (x : B) : Commute (Algebra.ofId L L a) (y x) := .all _ _
  refine ⟨(Algebra.TensorProduct.lift (Algebra.ofId L L) y hcomm).comp
    (Algebra.IsPushout.equiv K L B (L ⊗[E] H)).symm.toAlgHom, fun r c x hr hx ↦ ?_⟩
  have hx' := Algebra.IsPushout.equiv_symm_algebraMap_right (R := K) (S := L) (R' := B)
    (S' := L ⊗[E] H) ⟨x, Submodule.subset_span ⟨r, c, hr, hx⟩⟩
  refine hsep _ ?_
  convert hy ⟨x, Submodule.subset_span ⟨r, c, hr, hx⟩⟩
  rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
  exact (congrArg _ hx').trans ((Algebra.TensorProduct.lift_tmul _ _ hcomm _ _).trans
    ((congrArg (· * _) (map_one _)).trans (one_mul _)))

/-- **Existence of decent representatives.** Let `L` be complete for a nontrivial absolute value,
and let the automorphism `σ` of `L` over `E` fix `π` and preserve a valuation `v` with `v π ≠ 1`.
Let `K` be a dense subfield of `L` that contains the elements of `L` periodic under `σ`, and such
that the elements of `L` separable over `K` are periodic. Let `G = Spec H` be a smooth affine group
over `E`, and let `b ∈ G(L)` be such that the slope spaces of `b σ` on `L ⊗ H` span. Then there is
`g ∈ G(L)` such that `g b σ(g)⁻¹` is decent. -/
theorem exists_isDecentPoint_mul_mul_mapValue_inv {σ : L ≃ₐ[E] L} {π : Lˣ}
    (b : WithConv (H →ₐ[E] L)) (hσπ : σ π = π) (hv : ∀ x, v (σ x) = v x) (hvπ : v π ≠ 1)
    (hK : Function.periodicPts σ ⊆ Set.range (algebraMap K L))
    (hsep : ∀ x : L, IsSeparable K x → x ∈ Function.periodicPts σ)
    (hd : DenseRange (algebraMap K L))
    (h : ⨆ q, (Comodule.semilinearEndOfPoint H (σ : L →ₐ[E] L) b).slopeSpace (π : L) q = ⊤) :
    ∃ (g : WithConv (H →ₐ[E] L)) (r : ℕ) (l : L ⊗[E] H →ₐc[L] LaurentPolynomial L),
      IsDecentPoint σ π (g * b * (AlgHom.mapValue (σ : L →ₐ[E] L) g)⁻¹) r l := by
  obtain ⟨g, hg⟩ := exists_forall_mem_periodicPts (σ := (σ : L →ₐ[E] L)) hσπ hv π.ne_zero hvπ hK
    hsep hd h
  let g' : WithConv (H →ₐ[E] L) := AlgHom.baseChangePointsMulEquiv.symm (toConv g)
  have hg' : AlgHom.baseChangePointsMulEquiv g' = toConv g := MulEquiv.apply_symm_apply ..
  have hint := LinearMap.isInternal_slopeSpace hv π.ne_zero hvπ h
  obtain ⟨n, hn, l, hl, -⟩ := exists_pos_existsUnique_character_one_comp_eq
    (newtonHom π.ne_zero hσπ hint)
  -- Choose finitely many generators `T` on which some iterates of `b σ` are diagonal.
  rw [LinearMap.iSup_slopeSpace] at h
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := L) (A := L ⊗[E] H)
  obtain ⟨T, hT, hsT⟩ := Submodule.subset_span_finite_of_subset_span (R := L) (t := s)
    (s := {x | ∃ (r : ℕ) (c : ℤ), 0 < r ∧
      (Comodule.semilinearEndOfPoint H (σ : L →ₐ[E] L) b)^[r] x = (π : L) ^ c • x})
    (h ▸ Set.subset_univ _)
  have hadj : Algebra.adjoin L (T : Set (L ⊗[E] H)) = ⊤ :=
    top_unique (hs ▸ Algebra.adjoin_le (hsT.trans (Algebra.span_le_adjoin L _)))
  choose! ρ c hρ hc using fun x (hx : x ∈ T) ↦ hT hx
  choose! p hp hgp using fun x (hx : x ∈ T) ↦ hg (ρ x) (c x) x (hρ x hx) (hc x hx)
  -- `r = n m` is a common period of the generators and of the values of `g` at them.
  let m := ∏ x ∈ T, ρ x * p x
  have hm : 0 < m := Finset.prod_pos fun x hx ↦ Nat.mul_pos (hρ x hx) (hp x hx)
  refine ⟨g', n * m, _, isDecentPoint_mul_mul_mapValue_inv_of_forall_iterate_eq hσπ
    (Nat.mul_pos hn hm) hint (l := l.powCocharacter m) ?_ hadj (fun x hx ↦ ?_) fun x hx ↦ ?_⟩
  · simpa using character_one_comp_powCocharacter_eq hl m
  · obtain ⟨k, hk⟩ := ((dvd_mul_right (ρ x) (p x)).trans
      (Finset.dvd_prod_of_mem (fun x ↦ ρ x * p x) hx)).mul_left n
    exact ⟨c x * k, hk ▸ LinearMap.iterate_mul_apply_eq_zpow_smul hσπ (hc x hx) k⟩
  · rw [hg', ofConv_toConv]
    exact (hgp x hx).trans_dvd (((dvd_mul_left (p x) (ρ x)).trans
      (Finset.dvd_prod_of_mem (fun x ↦ ρ x * p x) hx)).mul_left n)

end TauCeti
