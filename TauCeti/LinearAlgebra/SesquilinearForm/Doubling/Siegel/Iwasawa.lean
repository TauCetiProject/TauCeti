/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.SesquilinearForm.Doubling.Siegel.Parabolic
public import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Submodule
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Algebra.Module.Lattice.Bezout
import TauCeti.Algebra.Module.Lattice.Endomorphism
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.LinearAlgebra.Basis.RangeSpan
import TauCeti.LinearAlgebra.FreeModule.Basic
import TauCeti.LinearAlgebra.Prod.Graph
import TauCeti.LinearAlgebra.SesquilinearForm.Doubling.Hyperbolic
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.IntegralFrame

/-!
# The Iwasawa decomposition for the Siegel parabolic of a doubled hermitian space

Let `E` be a commutative ring with an involution `σ` in which `2` is invertible, `(V, h)` a signed
hermitian space over `E`, and `GU(W)` the similitude group of the doubled space `W = V ⊕ (-V)`. Let
`R` be a subring of `E` preserved by `σ`, such as the maximal order of a quadratic étale algebra `E`
over a non-archimedean local field `F`. An `R`-submodule `L` of `V` with dual
`L^∨ = {x | h x y ∈ R for y ∈ L}` gives the `R`-submodule

`Λ(L) = {(x, -x) + (y, y) | 2 x ∈ L^∨, y ∈ L}`

of `W` (`TauCeti.SignedHermitianSpace.siegelLattice`), which is adapted to the polarization of `W`
by the antidiagonal and the diagonal and on which the doubled form takes values in `R`. If `E` is
the total ring of fractions of `R` and `L` is a free full lattice in `V`, then `Λ(L)` is a full
lattice in `W`. Let `K` be the stabilizer of `Λ(L)` in `GU(W)`
(`TauCeti.SignedHermitianSpace.siegelLatticeStabilizer`).

This file proves the **Iwasawa decomposition** `GU(W) = P K` for the Siegel parabolic `P`, the
stabilizer of the diagonal, when `E` is the total ring of fractions of `R`, the finitely generated
ideals of `R` are principal, and `L` is a full lattice. No assumption is made on the residue
characteristic or on the ramification of `E`, and `E` need not be a domain, so split algebras
`E = F × F` are covered. It also shows that the elements of `K` have multiplier in `Rˣ` when
`V ≠ 0`, and that those of `P ∩ K` restrict to the diagonal with determinant in `Rˣ`. So an absolute
value trivial on `Rˣ` is trivial on these determinants and, when `V ≠ 0`, on the multipliers.

## Main definitions

* `TauCeti.SignedHermitianSpace.siegelLattice`: the submodule `Λ(L)` of `V ⊕ (-V)`.
* `TauCeti.SignedHermitianSpace.siegelLatticeStabilizer`: its stabilizer `K` in `GU(W)`.

## Main results

* `TauCeti.SignedHermitianSpace.isFullLattice_siegelLattice`: `Λ(L)` is a full lattice when `L` is
  a free full lattice.
* `TauCeti.SignedHermitianSpace.siegelParabolic_mul_siegelLatticeStabilizer_eq_univ`: the Iwasawa
  decomposition `GU(W) = P K`.
* `TauCeti.SignedHermitianSpace.exists_units_algebraMap_eq_multiplier`: the multiplier of an element
  of `K` is a unit of `R`, when `V ≠ 0`.
* `TauCeti.SignedHermitianSpace.exists_units_algebraMap_eq_det_siegelDiagHom`: the determinant
  of the restriction to the diagonal of an element of `P ∩ K` is a unit of `R`.

## References

* E. Eischen, M. Harris, J.-S. Li and C. Skinner, *p-adic L-functions for unitary groups*,
  Forum Math. Pi 8 (2020), §4.1.
* [J. Tits, *Reductive groups over local fields*], §3.3.2.
-/

public section

open Module
open scoped Pointwise

namespace TauCeti.SignedHermitianSpace

/-! ### The lattice of a polarization and its stabilizer -/

section Lattice

variable {R E V : Type*} [CommRing R] [CommRing E] [Algebra R E] [Invertible (2 : E)]
  [AddCommGroup V] [Module E V] [Module R V] [IsScalarTower R E V] {σ : E →+* E} {ε : ℤˣ}
  (H : SignedHermitianSpace E V σ ε)
  (hσ : ∀ r : R, σ (algebraMap R E r) ∈ (1 : Submodule R E)) (L : Submodule R V)

/-- **The submodule `Λ(L)` of `V ⊕ (-V)` attached to an `R`-submodule `L` of `V`.** It consists of
the vectors `(x, -x) + (y, y)` with `2 x` in the dual `L^∨` and `y` in `L`, so it is the sum of a
submodule of the antidiagonal and one of the diagonal. The doubled form is integral on it
(`doubled_apply_mem_one_of_mem_siegelLattice`). It is a full lattice if `L` is a free full lattice
and `E` is the total ring of fractions of `R` (`isFullLattice_siegelLattice`). -/
def siegelLattice : Submodule R (V × V) :=
  ((H.form.dualSubmodule hσ L).comap
      ((LinearMap.fst E V V - LinearMap.snd E V V).restrictScalars R)) ⊓
    (L.comap (((⅟2 : E) • (LinearMap.fst E V V + LinearMap.snd E V V)).restrictScalars R))

/-- `Λ(L)` is the intersection of the preimages of `L^∨` under `w ↦ w.1 - w.2` and of `L` under
`w ↦ (w.1 + w.2) / 2`. -/
theorem siegelLattice_def :
    H.siegelLattice hσ L =
      ((H.form.dualSubmodule hσ L).comap
          ((LinearMap.fst E V V - LinearMap.snd E V V).restrictScalars R)) ⊓
        (L.comap (((⅟2 : E) • (LinearMap.fst E V V + LinearMap.snd E V V)).restrictScalars R)) :=
  (rfl)

variable {H hσ L}

/-- A vector `w` lies in `Λ(L)` exactly when `w.1 - w.2` is in `L^∨` and `(w.1 + w.2) / 2` is in
`L`. -/
theorem mem_siegelLattice_iff {w : V × V} :
    w ∈ H.siegelLattice hσ L ↔
      w.1 - w.2 ∈ H.form.dualSubmodule hσ L ∧ (⅟2 : E) • (w.1 + w.2) ∈ L :=
  Iff.rfl

/-- The diagonal vectors of `Λ(L)` are the `(y, y)` with `y ∈ L`. -/
@[simp]
theorem diag_mem_siegelLattice_iff {y : V} : (y, y) ∈ H.siegelLattice hσ L ↔ y ∈ L := by
  rw [mem_siegelLattice_iff, sub_self, ← two_smul E y, invOf_smul_smul]
  exact and_iff_right (zero_mem _)

/-- The antidiagonal vectors of `Λ(L)` are the `(x, -x)` with `2 x ∈ L^∨`. -/
@[simp]
theorem antidiag_mem_siegelLattice_iff {x : V} :
    (x, -x) ∈ H.siegelLattice hσ L ↔ (2 : E) • x ∈ H.form.dualSubmodule hσ L := by
  rw [mem_siegelLattice_iff, sub_neg_eq_add, add_neg_cancel, smul_zero, two_smul]
  exact and_iff_left (zero_mem _)

/-- **The doubled form is integral on `Λ(L)`.** -/
theorem doubled_apply_mem_one_of_mem_siegelLattice {w w' : V × V}
    (hw : w ∈ H.siegelLattice hσ L) (hw' : w' ∈ H.siegelLattice hσ L) :
    H.form.doubled w w' ∈ (1 : Submodule R E) := by
  rw [mem_siegelLattice_iff] at hw hw'
  have h₁ := LinearMap.mem_dualSubmodule.1 hw.1 _ hw'.2
  have h₂ := (LinearMap.mem_dualSubmodule_iff_flip H.form_swap).1 hw'.1 _ hw.2
  have h : H.form.doubled w w' = H.form (w.1 - w.2) ((⅟2 : E) • (w'.1 + w'.2)) +
      H.form ((⅟2 : E) • (w.1 + w.2)) (w'.1 - w'.2) := by
    -- twice the pairing of the polarization coordinates, which halve the differences
    have h := H.form.doubled_antidiagDiagEquiv ((antidiagDiagEquiv E V).symm w)
      ((antidiagDiagEquiv E V).symm w')
    rwa [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, antidiagDiagEquiv_symm_apply,
      antidiagDiagEquiv_symm_apply, smul_add, ← LinearMap.smul_apply, ← map_nsmul, ← map_nsmul,
      two_nsmul, two_nsmul, invOf_two_smul_add_invOf_two_smul,
      invOf_two_smul_add_invOf_two_smul] at h
  exact h ▸ add_mem h₁ h₂

variable (F : Type*) [Monoid F] [DistribMulAction F E] (H hσ L)

/-- **The stabilizer of the lattice `Λ(L)`** in the similitude group `GU(W)` of `W = V ⊕ (-V)`.
When `R` is the maximal order of a quadratic étale algebra over a non-archimedean local field in
which `2` is invertible and `L` is a full lattice of `V`, this is an open subgroup `K` with
`GU(W) = P K` for the Siegel parabolic `P`. -/
def siegelLatticeStabilizer : Subgroup (H.form.doubled.similitudeGroup F) :=
  (MulAction.stabilizer ((V × V) ≃ₗ[E] V × V) (H.siegelLattice hσ L : Set (V × V))).comap
    (H.form.doubled.similitudeToLinearEquiv F)

/-- The stabilizer of `Λ(L)` in `GU(W)` is the preimage of its stabilizer in the group of linear
automorphisms of `W`. -/
theorem siegelLatticeStabilizer_eq_comap :
    H.siegelLatticeStabilizer hσ L F =
      (MulAction.stabilizer ((V × V) ≃ₗ[E] V × V) (H.siegelLattice hσ L : Set (V × V))).comap
        (H.form.doubled.similitudeToLinearEquiv F) :=
  (rfl)

variable {F H hσ L}

/-- A similitude stabilizes `Λ(L)` exactly when it and its inverse map `Λ(L)` into itself. -/
theorem mem_siegelLatticeStabilizer_iff {g : H.form.doubled.similitudeGroup F} :
    g ∈ H.siegelLatticeStabilizer hσ L F ↔
      (∀ w ∈ H.siegelLattice hσ L, (g : ((V × V) ≃ₗ[E] V × V) × Fˣ).1 w ∈ H.siegelLattice hσ L) ∧
        ∀ w ∈ H.siegelLattice hσ L,
          (g : ((V × V) ≃ₗ[E] V × V) × Fˣ).1.symm w ∈ H.siegelLattice hσ L := by
  rw [siegelLatticeStabilizer, Subgroup.mem_comap, mem_stabilizer_set_iff_mapsTo,
    LinearMap.similitudeToLinearEquiv_apply]
  rfl

/-- An element of the stabilizer of `Λ(L)` maps `Λ(L)` into itself. -/
theorem apply_mem_siegelLattice {g : H.form.doubled.similitudeGroup F}
    (hg : g ∈ H.siegelLatticeStabilizer hσ L F) {w : V × V} (hw : w ∈ H.siegelLattice hσ L) :
    (g : ((V × V) ≃ₗ[E] V × V) × Fˣ).1 w ∈ H.siegelLattice hσ L :=
  (mem_siegelLatticeStabilizer_iff.1 hg).1 w hw

end Lattice

/-! ### The polarized frame of a basis -/

section Frame

variable {R E V : Type*} [CommRing R] [CommRing E] [Algebra R E] [Invertible (2 : E)]
  [AddCommGroup V] [Module E V] [Module R V] [IsScalarTower R E V] {σ : E →+* E} {ε : ℤˣ}
  {H : SignedHermitianSpace E V σ ε}

omit [Invertible (2 : E)] in
/-- A free full lattice over a ring `R` with total ring of fractions `E` is the span of a basis of
`V`, which has a dual family for the form. -/
private theorem exists_basis_dual_family [IsFractionRing R E] (H : SignedHermitianSpace E V σ ε)
    (L : Submodule R V) [L.IsFullLattice E] [Module.Free R L] :
    ∃ (n : ℕ) (b : Basis (Fin n) E V) (d : Fin n → V), L = Submodule.span R (Set.range b) ∧
      ∀ i j, H.form (b i) (d j) = if i = j then 1 else 0 := by
  have := IsFractionRing.idem R E
  have := Submodule.IsLattice.finite E L
  let b := (Module.Free.chooseFinBasis R L).extendOfIsFullLattice E
  choose d hd using H.exists_form_basis_apply_eq_ite b
  exact ⟨_, b, d, (Basis.span_range_extendOfIsFullLattice _).symm, fun i j ↦ hd j i⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [RingHomInvPair σ σ] {b : Basis ι E V} {d : ι → V}
  {hσ : ∀ r : R, σ (algebraMap R E r) ∈ (1 : Submodule R E)}

/-- In the frame of a basis `b` of `V`, the lattice `Λ(L)` of the span `L` of `b` is the lattice of
integral coordinates. -/
private theorem hyperbolicDoubled_mem_siegelLattice_iff
    (hbd : ∀ i j, H.form (b i) (d j) = if i = j then 1 else 0) (z : (ι → E) × (ι → E)) :
    IsometryEquiv.hyperbolicDoubled b hbd z ∈
        H.siegelLattice hσ (Submodule.span R (Set.range b)) ↔
      (∀ i, z.1 i ∈ (1 : Submodule R E)) ∧ ∀ i, z.2 i ∈ (1 : Submodule R E) := by
  rw [IsometryEquiv.hyperbolicDoubled_apply]
  set w := hyperbolicFrameMap E (fun i ↦ (b i, b i)) (fun i ↦ (⅟2 : E) • (d i, -d i)) z with hw
  rw [hyperbolicFrameMap_apply] at hw
  have hw₁ : w.1 = ∑ i, z.1 i • b i + (⅟2 : E) • ∑ i, z.2 i • d i := by
    simp only [hw, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Finset.smul_sum, smul_comm (⅟2 : E)]
  have hw₂ : w.2 = ∑ i, z.1 i • b i - (⅟2 : E) • ∑ i, z.2 i • d i := by
    simp only [hw, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Finset.smul_sum, smul_comm (⅟2 : E),
      smul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hsub : w.1 - w.2 = ∑ i, z.2 i • d i := by
    rw [hw₁, hw₂, add_sub_sub_cancel, ← add_smul, invOf_two_add_invOf_two, one_smul]
  have hadd : (⅟2 : E) • (w.1 + w.2) = ∑ i, z.1 i • b i := by
    rw [hw₁, hw₂, add_add_sub_cancel, smul_add, ← add_smul, invOf_two_add_invOf_two, one_smul]
  have h (j : ι) : H.form (b j) (∑ i, z.2 i • d i) = z.2 j := by simp [hbd]
  rw [mem_siegelLattice_iff, hsub, hadd, b.mem_span_range_iff_forall_repr_mem,
    LinearMap.mem_dualSubmodule_span, Set.forall_mem_range, and_comm]
  simp_rw [← LinearMap.apply_mem_one_comm hσ H.form_swap (v := b _), b.repr_sum_self, h,
    Submodule.mem_one, Set.mem_range]

/-- An isometry `k₀` of `H^ι` preserving the integral coordinates, as an isometry `f` of the
hyperbolic space over `R`, gives in the frame of `b` an element `k` of the stabilizer of `Λ(L)` for
the span `L` of `b`. -/
private theorem exists_mem_siegelLatticeStabilizer_apply_eq {F : Type*} [CommSemiring F]
    [Algebra F E] (hbd : ∀ i j, H.form (b i) (d j) = if i = j then 1 else 0) {τ : R →+* R}
    [RingHomInvPair τ τ] {f : IsometryEquiv (hyperbolic R τ ε ι) (hyperbolic R τ ε ι)}
    {k₀ : IsometryEquiv (hyperbolic E σ ε ι) (hyperbolic E σ ε ι)}
    (hk₀ : ∀ u, k₀ (algebraMap R E ∘ u.1, algebraMap R E ∘ u.2) =
      (algebraMap R E ∘ (f u).1, algebraMap R E ∘ (f u).2)) :
    ∃ k ∈ H.siegelLatticeStabilizer hσ (Submodule.span R (Set.range b)) F,
      ∀ z, (k : ((V × V) ≃ₗ[E] V × V) × Fˣ).1 (IsometryEquiv.hyperbolicDoubled b hbd z) =
        IsometryEquiv.hyperbolicDoubled b hbd (k₀ z) := by
  let ψ := IsometryEquiv.hyperbolicDoubled b hbd
  let k : IsometryEquiv H.doubled H.doubled := (ψ.symm.trans k₀).trans ψ
  have hk (z) : k (ψ z) = ψ (k₀ z) := by simp [k]
  -- `Λ(L)` is the range of the inclusion of the integral coordinates followed by `ψ`
  let j : (ι → R) × (ι → R) →ₗ[R] V × V := ψ.toLinearEquiv.toLinearMap.restrictScalars R ∘ₗ
    ((Algebra.linearMap R E).compLeft ι).prodMap ((Algebra.linearMap R E).compLeft ι)
  have hj : H.siegelLattice hσ (Submodule.span R (Set.range b)) = LinearMap.range j := by
    ext w
    obtain ⟨z, rfl⟩ := ψ.toLinearEquiv.surjective w
    refine (hyperbolicDoubled_mem_siegelLattice_iff hbd z).trans ?_
    simp [j, LinearMap.range_comp, LinearMap.range_prodMap, LinearMap.range_compLeft,
      Submodule.mem_prod, Submodule.mem_pi]
  -- and `k` preserves this range because `f` is an automorphism of the integral coordinates
  have hmap := LinearEquiv.map_range_of_intertwine (f.toLinearEquiv)
    (k.toLinearEquiv.restrictScalars R) j j fun u ↦
      (congrArg ψ (hk₀ u)).symm.trans (hk _).symm
  refine ⟨H.form.doubled.isometryToSimilitude F
    ⟨k.toLinearEquiv, H.doubled_form ▸ k.toLinearEquiv_mem_isometryGroup⟩, ?_, fun z ↦ ?_⟩
  · rw [siegelLatticeStabilizer_eq_comap, Subgroup.mem_comap,
      LinearMap.similitudeToLinearEquiv_apply, LinearMap.coe_isometryToSimilitude,
      MulAction.mem_stabilizer_iff, ← Set.image_smul, hj]
    exact congrArg SetLike.coe hmap
  · rw [LinearMap.coe_isometryToSimilitude]
    exact hk z

end Frame

/-! ### Free lattices -/

section Free

variable {R E V : Type*} [CommRing R] [CommRing E] [Algebra R E] [Invertible (2 : E)]
  [AddCommGroup V] [Module E V] [Module R V] [IsScalarTower R E V] {σ : E →+* E} {ε : ℤˣ}
  {H : SignedHermitianSpace E V σ ε}

/-- The lattice `Λ(L)` of a free full lattice `L` of `V` is a full lattice of `V ⊕ (-V)`. -/
theorem isFullLattice_siegelLattice [IsFractionRing R E] [RingHomInvPair σ σ]
    (hσ : ∀ r : R, σ (algebraMap R E r) ∈ (1 : Submodule R E)) (L : Submodule R V)
    [L.IsFullLattice E] [Module.Free R L] : (H.siegelLattice hσ L).IsFullLattice E := by
  obtain ⟨n, b, d, rfl, hbd⟩ := H.exists_basis_dual_family L
  -- `Λ(L)` is the span of the polarized frame of `b`, a basis of `V ⊕ (-V)`
  let ψ := (IsometryEquiv.hyperbolicDoubled b hbd).toLinearEquiv
  let B := ((Pi.basisFun E _).prod (Pi.basisFun E _)).map ψ
  have hB : H.siegelLattice hσ (Submodule.span R (Set.range b)) =
      Submodule.span R (Set.range B) := by
    ext w
    obtain ⟨z, rfl⟩ := ψ.surjective w
    refine (hyperbolicDoubled_mem_siegelLattice_iff hbd z).trans <|
      Iff.trans ?_ (B.mem_span_range_iff_forall_repr_mem _).symm
    simp [B]
  rw [hB]
  infer_instance

/-- **The multipliers of the stabilizer of `Λ(L)` are units.** If `V ≠ 0`, the multiplier of an
element of `GU(W)` stabilizing `Λ(L)` for a free full lattice `L` is the image of a unit of `R`. For
`V = 0` every element of `Fˣ` is the multiplier of a similitude of `W = 0`. -/
theorem exists_units_algebraMap_eq_multiplier [IsFractionRing R E] [Nontrivial V] {F : Type*}
    [CommSemiring F] [Algebra F E]
    {hσ : ∀ r : R, σ (algebraMap R E r) ∈ (1 : Submodule R E)} {L : Submodule R V}
    [L.IsFullLattice E] [Module.Free R L] {g : H.form.doubled.similitudeGroup F}
    (hg : g ∈ H.siegelLatticeStabilizer hσ L F) :
    ∃ u : Rˣ, algebraMap R E u =
      algebraMap F E ((g : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 : F) := by
  -- `Λ(L)` contains two vectors `x`, `y` with product `1`
  obtain ⟨n, b, d, rfl, hbd⟩ := H.exists_basis_dual_family L
  have : Nontrivial E := Module.nontrivial E V
  obtain ⟨i⟩ := b.index_nonempty
  have hxy := (isHyperbolicFrame_doubled hbd).form_left_right i i
  rw [ite_eq_left rfl, doubled_form, Prod.smul_mk, smul_neg] at hxy
  have hx : (b i, b i) ∈ H.siegelLattice hσ (Submodule.span R (Set.range b)) :=
    diag_mem_siegelLattice_iff.2 (Submodule.subset_span ⟨i, rfl⟩)
  have hy : ((⅟2 : E) • d i, -((⅟2 : E) • d i)) ∈
      H.siegelLattice hσ (Submodule.span R (Set.range b)) := by
    rw [antidiag_mem_siegelLattice_iff, smul_invOf_smul, LinearMap.mem_dualSubmodule_span]
    rintro _ ⟨j, rfl⟩
    rw [← LinearMap.apply_mem_one_comm hσ H.form_swap, hbd]
    split_ifs
    exacts [Submodule.mem_one.2 ⟨1, map_one _⟩, zero_mem _]
  -- so the multiplier `c = h (g x) (g y)` of any `g` in the stabilizer lies in `R`
  have key {g : H.form.doubled.similitudeGroup F}
      (hg : g ∈ H.siegelLatticeStabilizer hσ (Submodule.span R (Set.range b)) F) :
      algebraMap F E ((g : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 : F) ∈ Set.range (algebraMap R E) := by
    have h := doubled_apply_mem_one_of_mem_siegelLattice
      (apply_mem_siegelLattice hg hx) (apply_mem_siegelLattice hg hy)
    rwa [H.form.doubled.similitudeGroup_map_app_eq_algebraMap_mul g, hxy, mul_one,
      Submodule.mem_one] at h
  obtain ⟨u, hu⟩ := exists_units_map_eq_of_mem_range (IsFractionRing.injective R E)
    (u := Units.map (algebraMap F E : F →* E) (g : ((V × V) ≃ₗ[E] V × V) × Fˣ).2)
    (key hg) (key (inv_mem hg))
  exact ⟨u, congrArg Units.val hu⟩

/-- **On `P ∩ K` the determinant of the restriction to the diagonal is a unit.** For an element `p`
of the Siegel parabolic stabilizing `Λ(L)`, where `L` is a free full lattice, the restriction `Δ(p)`
to the diagonal stabilizes `L`, so its determinant is the image of a unit of `R`. -/
theorem exists_units_algebraMap_eq_det_siegelDiagHom {F : Type*} [Monoid F] [DistribMulAction F E]
    {hσ : ∀ r : R, σ (algebraMap R E r) ∈ (1 : Submodule R E)} {L : Submodule R V}
    [L.IsFullLattice E] [Module.Free R L] {p : H.form.siegelParabolic F}
    (hp : Subgroup.inclusion (H.form.siegelParabolic_le F) p ∈ H.siegelLatticeStabilizer hσ L F) :
    ∃ u : Rˣ, algebraMap R E u =
      LinearMap.det (H.form.siegelDiagHom F p : Module.End E V) := by
  have key {p : H.form.siegelParabolic F} (hp : Subgroup.inclusion (H.form.siegelParabolic_le F) p ∈
      H.siegelLatticeStabilizer hσ L F) (y : V) (hy : y ∈ L) : H.form.siegelDiagHom F p y ∈ L := by
    have h := apply_mem_siegelLattice hp (diag_mem_siegelLattice_iff.2 hy)
    rw [Subgroup.coe_inclusion, LinearMap.siegelDiagHom_apply_diag] at h
    exact diag_mem_siegelLattice_iff.1 h
  refine Submodule.IsFullLattice.exists_units_algebraMap_eq_det_of_mem_stabilizer L
    (mem_stabilizer_set_iff_mapsTo.2 ⟨key hp, ?_⟩)
  rw [← map_inv]
  exact key (by rw [map_inv]; exact inv_mem hp)

end Free

/-! ### The Iwasawa decomposition -/

section Iwasawa

variable {R F E V : Type*} [CommRing R] [IsBezout R] [CommSemiring F] [CommRing E]
  [Algebra F E] [Algebra R E] [IsFractionRing R E] [Invertible (2 : E)]
  [AddCommGroup V] [Module E V] [Module.Free E V] [Module R V]
  [IsScalarTower R E V] {σ : E →+* E} [RingHomInvPair σ σ] {ε : ℤˣ}
  {H : SignedHermitianSpace E V σ ε}

/-- For every similitude `γ` of the doubled space, some element of the stabilizer of `Λ(L)` carries
the diagonal to the same submodule as `γ`. -/
private theorem exists_mem_siegelLatticeStabilizer_map_graph_eq
    (hσ : ∀ r : R, σ (algebraMap R E r) ∈ (1 : Submodule R E)) (L : Submodule R V)
    [L.IsFullLattice E] (γ : H.form.doubled.similitudeGroup F) :
    ∃ k ∈ H.siegelLatticeStabilizer hσ L F,
      (LinearMap.id : V →ₗ[E] V).graph.map
          ((k : ((V × V) ≃ₗ[E] V × V) × Fˣ).1 : V × V →ₗ[E] V × V) =
        (LinearMap.id : V →ₗ[E] V).graph.map
          ((γ : ((V × V) ≃ₗ[E] V × V) × Fˣ).1 : V × V →ₗ[E] V × V) := by
  -- a basis `b` of `V` spanning `L`, with a dual family, gives an isometry `ψ` from `H^ι`
  have := Submodule.IsFullLattice.free_of_isBezout E L
  obtain ⟨n, b, d, rfl, hbd⟩ := H.exists_basis_dual_family L
  let ψ := IsometryEquiv.hyperbolicDoubled b hbd
  let D := (LinearMap.id : V →ₗ[E] V).graph
  have hD : D = Submodule.span E (Set.range fun i ↦ (b i, b i)) :=
    (b.span_range_prodMk_eq_graph LinearMap.id).symm
  -- `ψ` carries the first coordinate subspace `U` of `H^ι` onto the diagonal `D`
  let U := LinearMap.range (LinearMap.inl E (Fin n → E) (Fin n → E))
  have hψ : U.map ψ.toLinearEquiv.toLinearMap = D := by
    rw [hD, IsometryEquiv.toLinearMap_hyperbolicDoubled, map_range_inl_hyperbolicFrameMap]
  -- some isometry `k₀` of the integral lattice moves `U` as `γ` does
  have hγ : H.doubled.IsHyperbolicFrame _ _ := (isHyperbolicFrame_doubled hbd).similitude (F := F)
    ⟨γ, by rw [doubled_form]; exact γ.property⟩
  obtain ⟨τ, _, hτ⟩ := σ.exists_ringHomInvPair_algebraMap_eq (IsFractionRing.injective R E)
    fun r ↦ Submodule.mem_one.1 (hσ r)
  obtain ⟨f, k₀, hk₀, hk₀γ⟩ := (hγ.map (f := ψ.symm.toLinearEquiv.toLinearMap)
    ψ.symm.map_app).exists_isometryEquiv_hyperbolic_map_range_inl_eq hτ
  have hk₀U : U.map k₀.toLinearEquiv.toLinearMap =
      (D.map ((γ : ((V × V) ≃ₗ[E] V × V) × Fˣ).1 : V × V →ₗ[E] V × V)).map
        ψ.symm.toLinearEquiv.toLinearMap := by
    rw [hD, Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
    exact hk₀γ
  obtain ⟨k, hkmem, hk⟩ := exists_mem_siegelLatticeStabilizer_apply_eq (F := F) hbd hk₀
  rw [IsometryEquiv.toLinearEquiv_symm] at hk₀U
  refine ⟨k, hkmem, ?_⟩
  calc D.map ((k : ((V × V) ≃ₗ[E] V × V) × Fˣ).1 : V × V →ₗ[E] V × V)
      = (U.map k₀.toLinearEquiv.toLinearMap).map ψ.toLinearEquiv.toLinearMap := by
        rw [← hψ, ← Submodule.map_comp, ← Submodule.map_comp]
        exact congrArg (Submodule.map · U) (LinearMap.ext hk)
    _ = D.map ((γ : ((V × V) ≃ₗ[E] V × V) × Fˣ).1 : V × V →ₗ[E] V × V) :=
        (Submodule.map_symm_eq_iff ψ.toLinearEquiv).1 hk₀U.symm

/-- **The Iwasawa decomposition for the Siegel parabolic.** Let `E` be the total ring of fractions
of a ring `R` whose finitely generated ideals are principal, and `L` a full `R`-lattice in `V`.
Every similitude of the doubled space `V ⊕ (-V)` is the product of an element of the Siegel
parabolic and an element stabilizing the lattice `Λ(L)`: `GU(W) = P K`. -/
theorem siegelParabolic_mul_siegelLatticeStabilizer_eq_univ
    (hσ : ∀ r : R, σ (algebraMap R E r) ∈ (1 : Submodule R E)) (L : Submodule R V)
    [L.IsFullLattice E] :
    ((H.form.siegelParabolic F).subgroupOf (H.form.doubled.similitudeGroup F) : Set _) *
      (H.siegelLatticeStabilizer hσ L F : Set (H.form.doubled.similitudeGroup F)) = Set.univ := by
  refine Set.eq_univ_of_forall fun g ↦ ?_
  obtain ⟨k, hk, hkD⟩ := exists_mem_siegelLatticeStabilizer_map_graph_eq hσ L g⁻¹
  refine Set.mem_mul.2 ⟨g * k, ?_, k⁻¹, inv_mem hk, by simp⟩
  rw [SetLike.mem_coe, Subgroup.mem_subgroupOf, LinearMap.mem_siegelParabolic_iff]
  refine ⟨(g * k).property, ?_⟩
  -- `k` carries the diagonal to its image under `g⁻¹`, which `g` carries back
  rw [Subgroup.coe_mul, Prod.fst_mul, LinearEquiv.coe_toLinearMap_mul, Module.End.mul_eq_comp,
    Submodule.map_comp]
  exact (Submodule.map_symm_eq_iff _).1 hkD.symm

end Iwasawa

end TauCeti.SignedHermitianSpace
