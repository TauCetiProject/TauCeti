/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.LinearAlgebra.SesquilinearForm.Doubling.Siegel.Parabolic
public import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Submodule
import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.Lattice.Bezout
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.LinearAlgebra.Basis.RangeSpan
import TauCeti.LinearAlgebra.Prod.Graph
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Dual
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.IntegralFrame

/-!
# The Iwasawa decomposition for the Siegel parabolic of a doubled hermitian space

Let `E` be a commutative ring with an involution `σ` in which `2` is invertible, `(V, h)` a signed
hermitian space over `E`, and `GU(W)` the similitude group of the doubled space `W = V ⊕ (-V)`. Let
`R` be a subring of `E` preserved by `σ`, such as the maximal order of a quadratic étale algebra `E`
over a non-archimedean local field `F`. An `R`-lattice `L` in `V` with dual lattice
`L^∨ = {x | h x y ∈ R for y ∈ L}` gives the lattice

`Λ(L) = {(x, -x) + (y, y) | 2 x ∈ L^∨, y ∈ L}`

of `W` (`TauCeti.SignedHermitianSpace.siegelLattice`), which is adapted to the polarization of `W`
by the antidiagonal and the diagonal and on which the doubled form takes values in `R`. Let `K` be
the stabilizer of `Λ(L)` in `GU(W)` (`TauCeti.SignedHermitianSpace.siegelLatticeStabilizer`).

This file proves the **Iwasawa decomposition** `GU(W) = P K` for the Siegel parabolic `P`, the
stabilizer of the diagonal, when `E` is the total ring of fractions of `R`, the finitely generated
ideals of `R` are principal, and `L` is a full lattice. No assumption is made on the residue
characteristic or on the ramification of `E`, and `E` need not be a domain, so split algebras
`E = F × F` are covered. It also shows that the elements of `K` have multiplier in `Rˣ`, and those
of `P ∩ K` restrict to the diagonal with determinant in `Rˣ`. So an absolute value trivial on
`Rˣ` is trivial on both.

## Main definitions

* `TauCeti.SignedHermitianSpace.siegelLattice`: the lattice `Λ(L)` of `V ⊕ (-V)`.
* `TauCeti.SignedHermitianSpace.siegelLatticeStabilizer`: its stabilizer `K` in `GU(W)`.

## Main results

* `TauCeti.SignedHermitianSpace.isFullLattice_siegelLattice`: `Λ(L)` is a full lattice when `L` is.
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

/-- **The lattice of `V ⊕ (-V)` attached to a lattice `L` of `V`.** It consists of the vectors
`(x, -x) + (y, y)` with `2 x` in the dual lattice `L^∨` and `y` in `L`, so it is the sum of a
lattice in the antidiagonal and one in the diagonal. The doubled form is integral on it
(`doubled_apply_mem_one_of_mem_siegelLattice`). -/
def siegelLattice : Submodule R (V × V) :=
  ((H.form.dualSubmodule hσ L).comap
      ((LinearMap.fst E V V - LinearMap.snd E V V).restrictScalars R)) ⊓
    (L.comap (((⅟2 : E) • (LinearMap.fst E V V + LinearMap.snd E V V)).restrictScalars R))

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
  have hσ2 : σ (⅟2 : E) = ⅟2 := by
    refine (invOf_eq_right_inv ?_).symm
    have h := congrArg σ (mul_invOf_self (2 : E))
    rwa [map_mul, map_ofNat, map_one] at h
  have h : H.form.doubled w w' = H.form (w.1 - w.2) ((⅟2 : E) • (w'.1 + w'.2)) +
      H.form ((⅟2 : E) • (w.1 + w.2)) (w'.1 - w'.2) := by
    have h2 : (⅟2 : E) + ⅟2 = 1 := invOf_two_add_invOf_two
    simp only [LinearMap.doubled_apply, map_sub, map_add, map_smulₛₗ, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hσ2, RingHom.id_apply]
    linear_combination (-(H.form w.1 w'.1) + H.form w.2 w'.2) * h2
  exact h ▸ add_mem h₁ h₂

variable (F : Type*) [CommRing F] [Algebra F E] (H hσ L)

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
  {H : SignedHermitianSpace E V σ ε} {ι : Type*} [DecidableEq ι]

/-- Dual bases `b`, `d` of `V` give the hyperbolic frame `(bᵢ, bᵢ)`, `(dᵢ, -dᵢ) / 2` of the doubled
space. -/
private theorem isHyperbolicFrame_doubled {b d : ι → V}
    (hbd : ∀ i j, H.form (b i) (d j) = if i = j then 1 else 0) :
    H.doubled.IsHyperbolicFrame (fun i ↦ (b i, b i)) (fun i ↦ (⅟2 : E) • (d i, -d i)) where
  form_left i j := by simp
  form_right i j := by
    rw [doubled_form, map_smulₛₗ, map_smulₛₗ, LinearMap.smul_apply, LinearMap.doubled_apply]
    simp
  form_left_right i j := by
    rw [doubled_form, map_smul, LinearMap.doubled_apply_diag_antidiag, hbd, two_nsmul, ← two_mul,
      smul_eq_mul, invOf_mul_cancel_left]

/-- In the frame of a basis `b` of `V`, the lattice `Λ(L)` of the span `L` of `b` is the lattice of
integral coordinates. -/
private theorem hyperbolicFrameMap_mem_siegelLattice_iff [Fintype ι] {b : Basis ι E V} {d : ι → V}
    {hσ : ∀ r : R, σ (algebraMap R E r) ∈ (1 : Submodule R E)}
    (hbd : ∀ i j, H.form (b i) (d j) = if i = j then 1 else 0) (z : (ι → E) × (ι → E)) :
    hyperbolicFrameMap E (fun i ↦ (b i, b i)) (fun i ↦ (⅟2 : E) • (d i, -d i)) z ∈
        H.siegelLattice hσ (Submodule.span R (Set.range b)) ↔
      ∃ u : (ι → R) × (ι → R), (algebraMap R E ∘ u.1, algebraMap R E ∘ u.2) = z := by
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
  rw [mem_siegelLattice_iff, hsub, hadd, b.mem_span_range_iff_forall_repr_mem,
    LinearMap.mem_dualSubmodule_span, Set.forall_mem_range]
  simp_rw [← LinearMap.apply_mem_one_comm hσ H.form_swap (v := b _), b.repr_sum_self]
  have h (j : ι) : H.form (b j) (∑ i, z.2 i • d i) = z.2 j := by simp [hbd]
  simp_rw [h, Submodule.mem_one]
  refine ⟨fun ⟨h₂, h₁⟩ ↦ ?_, ?_⟩
  · choose u₂ hu₂ using h₂
    choose u₁ hu₁ using h₁
    exact ⟨(u₁, u₂), Prod.ext (funext hu₁) (funext hu₂)⟩
  · rintro ⟨u, rfl⟩
    exact ⟨fun j ↦ ⟨u.2 j, rfl⟩, fun j ↦ ⟨u.1 j, rfl⟩⟩

/-- The isometry from the hyperbolic space `H^ι` to the doubled space given by a basis `b` of `V`
and its dual basis `d`. -/
private noncomputable def frameIsometry [RingHomInvPair σ σ] [Fintype ι] (b : Basis ι E V)
    {d : ι → V} (hbd : ∀ i j, H.form (b i) (d j) = if i = j then 1 else 0) :
    IsometryEquiv (hyperbolic E σ ε ι) H.doubled :=
  .ofSurjective _ (isHyperbolicFrame_doubled hbd).form_hyperbolicFrameMap
    ((isHyperbolicFrame_doubled hbd).surjective_hyperbolicFrameMap
      (b.equivFun.symm.prodCongr b.equivFun.symm).surjective)

private theorem toLinearMap_frameIsometry [RingHomInvPair σ σ] [Fintype ι] (b : Basis ι E V)
    {d : ι → V} (hbd : ∀ i j, H.form (b i) (d j) = if i = j then 1 else 0) :
    (frameIsometry b hbd).toLinearEquiv.toLinearMap =
      hyperbolicFrameMap E (fun i ↦ (b i, b i)) (fun i ↦ (⅟2 : E) • (d i, -d i)) :=
  LinearMap.ext <| congrFun <| IsometryEquiv.coe_ofSurjective _
    (isHyperbolicFrame_doubled hbd).form_hyperbolicFrameMap _

private theorem frameIsometry_mem_siegelLattice_iff [RingHomInvPair σ σ] [Fintype ι]
    {b : Basis ι E V} {d : ι → V} {hσ : ∀ r : R, σ (algebraMap R E r) ∈ (1 : Submodule R E)}
    (hbd : ∀ i j, H.form (b i) (d j) = if i = j then 1 else 0) (z : (ι → E) × (ι → E)) :
    frameIsometry b hbd z ∈ H.siegelLattice hσ (Submodule.span R (Set.range b)) ↔
      ∃ u : (ι → R) × (ι → R), (algebraMap R E ∘ u.1, algebraMap R E ∘ u.2) = z := by
  have h : frameIsometry b hbd z = _ := LinearMap.congr_fun (toLinearMap_frameIsometry b hbd) z
  rw [h, hyperbolicFrameMap_mem_siegelLattice_iff hbd]

end Frame

/-! ### The Iwasawa decomposition -/

section Iwasawa

variable {R F E V : Type*} [CommRing R] [IsBezout R] [CommRing F] [CommRing E]
  [Algebra F E] [Algebra R E] [IsFractionRing R E] [Invertible (2 : E)]
  [AddCommGroup V] [Module E V] [Module.Free E V] [Module.Finite E V] [Module R V]
  [IsScalarTower R E V] {σ : E →+* E} [RingHomInvPair σ σ] {ε : ℤˣ}
  {H : SignedHermitianSpace E V σ ε}

omit [IsBezout R] [Invertible (2 : E)] in
/-- An involution of `E` mapping `R` into itself restricts to an involution of `R`. -/
private theorem exists_ringHom_algebraMap_eq
    (hσ : ∀ r : R, σ (algebraMap R E r) ∈ (1 : Submodule R E)) :
    ∃ τ : R →+* R, RingHomInvPair τ τ ∧ ∀ r, algebraMap R E (τ r) = σ (algebraMap R E r) := by
  have hinj := IsFractionRing.injective R E
  choose t ht using fun r ↦ Submodule.mem_one.1 (hσ r)
  let τ : R →+* R :=
    { toFun := t
      map_one' := hinj (by simp [ht])
      map_mul' a b := hinj (by simp [ht])
      map_zero' := hinj (by simp [ht])
      map_add' a b := hinj (by simp [ht]) }
  have hττ : τ.comp τ = RingHom.id R := RingHom.ext fun r ↦ hinj <| by
    rw [RingHom.comp_apply, RingHom.id_apply]
    exact (ht _).trans ((congrArg σ (ht r)).trans RingHomInvPair.comp_apply_eq₂)
  exact ⟨τ, ⟨hττ, hττ⟩, ht⟩

/-- The lattice `Λ(L)` of a full lattice `L` of `V` is a full lattice of `V ⊕ (-V)`. -/
theorem isFullLattice_siegelLattice (hσ : ∀ r : R, σ (algebraMap R E r) ∈ (1 : Submodule R E))
    (L : Submodule R V) [L.IsFullLattice E] : (H.siegelLattice hσ L).IsFullLattice E := by
  classical
  have := Submodule.IsFullLattice.free_of_isBezout E L
  obtain ⟨b, rfl⟩ := L.exists_basis_eq_span (Module.Free.chooseBasis E V)
  have := IsFractionRing.idem R E
  choose d hd using H.exists_form_basis_apply_eq_ite b
  have hbd (i j) : H.form (b i) (d j) = if i = j then 1 else 0 := hd j i
  -- `Λ(L)` is the span of the polarized frame of `b`, a basis of `V ⊕ (-V)`
  let ψ := (frameIsometry b hbd).toLinearEquiv
  let B := ((Pi.basisFun E _).prod (Pi.basisFun E _)).map ψ
  have hB : H.siegelLattice hσ (Submodule.span R (Set.range b)) =
      Submodule.span R (Set.range B) := by
    ext w
    obtain ⟨z, rfl⟩ := ψ.surjective w
    refine (frameIsometry_mem_siegelLattice_iff hbd z).trans <|
      Iff.trans ?_ (B.mem_span_range_iff_forall_repr_mem _).symm
    simp only [B, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, Sum.forall,
      Basis.prod_repr_inl, Basis.prod_repr_inr, Pi.basisFun_repr]
    refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
    · rintro ⟨u, rfl⟩
      exact ⟨fun i ↦ ⟨u.1 i, rfl⟩, fun i ↦ ⟨u.2 i, rfl⟩⟩
    · choose u₁ hu₁ using h₁
      choose u₂ hu₂ using h₂
      exact ⟨(u₁, u₂), Prod.ext (funext hu₁) (funext hu₂)⟩
  rw [hB]
  infer_instance

omit [IsBezout R] [IsFractionRing R E] [Module.Free E V] [Module.Finite E V] in
/-- An isometry `k₀` of `H^ι` preserving the integral coordinates, as an isometry `f` of the
hyperbolic space over `R`, gives in the frame of `b` an element `k` of the stabilizer of `Λ(L)` for
the span `L` of `b`. -/
private theorem exists_mem_siegelLatticeStabilizer_apply_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {hσ : ∀ r : R, σ (algebraMap R E r) ∈ (1 : Submodule R E)} {b : Basis ι E V} {d : ι → V}
    (hbd : ∀ i j, H.form (b i) (d j) = if i = j then 1 else 0) {τ : R →+* R} [RingHomInvPair τ τ]
    {f : IsometryEquiv (hyperbolic R τ ε ι) (hyperbolic R τ ε ι)}
    {k₀ : IsometryEquiv (hyperbolic E σ ε ι) (hyperbolic E σ ε ι)}
    (hk₀ : ∀ u, k₀ (algebraMap R E ∘ u.1, algebraMap R E ∘ u.2) =
      (algebraMap R E ∘ (f u).1, algebraMap R E ∘ (f u).2)) :
    ∃ k ∈ H.siegelLatticeStabilizer hσ (Submodule.span R (Set.range b)) F,
      ∀ z, (k : ((V × V) ≃ₗ[E] V × V) × Fˣ).1 (frameIsometry b hbd z) =
        frameIsometry b hbd (k₀ z) := by
  let ψ := frameIsometry b hbd
  let k : IsometryEquiv H.doubled H.doubled := (ψ.symm.trans k₀).trans ψ
  have hk (z) : k (ψ z) = ψ (k₀ z) := by simp [k]
  have hmem (u : _ × _) : ψ (algebraMap R E ∘ u.1, algebraMap R E ∘ u.2) ∈
      H.siegelLattice hσ (Submodule.span R (Set.range b)) :=
    (frameIsometry_mem_siegelLattice_iff hbd _).2 ⟨u, rfl⟩
  have hmem' {w} (hw : w ∈ H.siegelLattice hσ (Submodule.span R (Set.range b))) :
      ∃ u : _ × _, ψ (algebraMap R E ∘ u.1, algebraMap R E ∘ u.2) = w := by
    obtain ⟨z, rfl⟩ := ψ.toLinearEquiv.surjective w
    obtain ⟨u, rfl⟩ := (frameIsometry_mem_siegelLattice_iff hbd z).1 hw
    exact ⟨u, rfl⟩
  refine ⟨⟨(k.toLinearEquiv, 1), LinearMap.mem_similitudeGroup_iff.2 fun v w ↦ by
      rw [one_smul, ← doubled_form]; exact k.map_app v w⟩,
    mem_siegelLatticeStabilizer_iff.2 ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩, hk⟩
  · obtain ⟨u, rfl⟩ := hmem' hw
    have h := hmem (f u)
    rw [← hk₀, ← hk] at h
    exact h
  · obtain ⟨u, rfl⟩ := hmem' hw
    have h := hmem (f.symm u)
    rw [← k.symm_apply_apply (ψ _), hk, hk₀, f.apply_symm_apply, ← k.coe_symm_toLinearEquiv] at h
    exact h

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
  classical
  -- a basis `b` of `V` spanning `L`, with its dual basis, gives an isometry `ψ` from `H^ι`
  have := Submodule.IsFullLattice.free_of_isBezout E L
  obtain ⟨b, rfl⟩ := L.exists_basis_eq_span (Module.Free.chooseBasis E V)
  have := IsFractionRing.idem R E
  choose d hd using H.exists_form_basis_apply_eq_ite b
  have hbd (i j) : H.form (b i) (d j) = if i = j then 1 else 0 := hd j i
  let ψ := frameIsometry b hbd
  have hψ := toLinearMap_frameIsometry b hbd
  -- some isometry `k₀` of the integral lattice moves the span of the first half of the standard
  -- frame as `γ` does
  have hγ : H.doubled.IsHyperbolicFrame _ _ := (isHyperbolicFrame_doubled hbd).similitude (F := F)
    ⟨γ, by rw [doubled_form]; exact γ.property⟩
  obtain ⟨τ, _, hτ⟩ := exists_ringHom_algebraMap_eq hσ
  obtain ⟨f, k₀, hk₀, hk₀γ⟩ := (hγ.map (f := ψ.symm.toLinearEquiv.toLinearMap)
    ψ.symm.map_app).exists_isometryEquiv_hyperbolic_map_range_inl_eq hτ
  obtain ⟨k, hkmem, hk⟩ := exists_mem_siegelLatticeStabilizer_apply_eq (F := F) hbd hk₀
  refine ⟨k, hkmem, ?_⟩
  -- both sides are the span of the vectors `γ (bᵢ, bᵢ)`
  have h : ((k : ((V × V) ≃ₗ[E] V × V) × Fˣ).1 : V × V →ₗ[E] V × V) ∘ₗ
      ψ.toLinearEquiv.toLinearMap =
        ψ.toLinearEquiv.toLinearMap ∘ₗ k₀.toLinearEquiv.toLinearMap := LinearMap.ext hk
  have h' : ψ.toLinearEquiv.toLinearMap ∘ₗ ψ.symm.toLinearEquiv.toLinearMap = LinearMap.id :=
    LinearMap.ext ψ.apply_symm_apply
  rw [← b.span_range_prodMk_eq_graph]
  simp only [LinearMap.id_apply]
  rw [← map_range_inl_hyperbolicFrameMap, ← hψ, ← Submodule.map_comp, h,
    Submodule.map_comp, hk₀γ, Submodule.map_span, ← Set.range_comp, ← Function.comp_assoc,
    ← LinearMap.coe_comp, h', hψ, map_range_inl_hyperbolicFrameMap, Submodule.map_span,
    ← Set.range_comp]
  rfl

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
  have h : ((g * k : H.form.doubled.similitudeGroup F) : ((V × V) ≃ₗ[E] V × V) × Fˣ).1 =
      (g : ((V × V) ≃ₗ[E] V × V) × Fˣ).1 * (k : ((V × V) ≃ₗ[E] V × V) × Fˣ).1 := rfl
  have h' : (g : ((V × V) ≃ₗ[E] V × V) × Fˣ).1 *
      ((g⁻¹ : H.form.doubled.similitudeGroup F) : ((V × V) ≃ₗ[E] V × V) × Fˣ).1 = 1 :=
    mul_inv_cancel _
  rw [h, LinearEquiv.coe_toLinearMap_mul, Module.End.mul_eq_comp, Submodule.map_comp, hkD,
    ← Submodule.map_comp, ← Module.End.mul_eq_comp, ← LinearEquiv.coe_toLinearMap_mul, h']
  exact Submodule.map_id _

omit [RingHomInvPair σ σ] in
/-- **The multipliers of the stabilizer of `Λ(L)` are units.** If `V ≠ 0`, the multiplier of an
element of `GU(W)` stabilizing the lattice `Λ(L)` is the image of a unit of `R`. For `V = 0` every
element of `Fˣ` is the multiplier of a similitude of `W = 0`. -/
theorem exists_units_algebraMap_eq_multiplier [Nontrivial V]
    {hσ : ∀ r : R, σ (algebraMap R E r) ∈ (1 : Submodule R E)} {L : Submodule R V}
    [L.IsFullLattice E] {g : H.form.doubled.similitudeGroup F}
    (hg : g ∈ H.siegelLatticeStabilizer hσ L F) :
    ∃ u : Rˣ, algebraMap R E u =
      algebraMap F E ((g : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 : F) := by
  classical
  -- `Λ(L)` contains two vectors `x`, `y` with product `1`
  have := Submodule.IsFullLattice.free_of_isBezout E L
  obtain ⟨b, rfl⟩ := L.exists_basis_eq_span (Module.Free.chooseBasis E V)
  have : Nontrivial E := Module.nontrivial E V
  obtain ⟨i⟩ := b.index_nonempty
  have := IsFractionRing.idem R E
  choose d hd using H.exists_form_basis_apply_eq_ite b
  have hxy := (isHyperbolicFrame_doubled (H := H) fun i j ↦ hd j i).form_left_right i i
  rw [ite_eq_left rfl, doubled_form, Prod.smul_mk, smul_neg] at hxy
  have hx : (b i, b i) ∈ H.siegelLattice hσ (Submodule.span R (Set.range b)) :=
    diag_mem_siegelLattice_iff.2 (Submodule.subset_span ⟨i, rfl⟩)
  have hy : ((⅟2 : E) • d i, -((⅟2 : E) • d i)) ∈
      H.siegelLattice hσ (Submodule.span R (Set.range b)) := by
    rw [antidiag_mem_siegelLattice_iff, smul_invOf_smul, LinearMap.mem_dualSubmodule_span]
    rintro _ ⟨j, rfl⟩
    rw [← LinearMap.apply_mem_one_comm hσ H.form_swap, hd]
    split_ifs
    exacts [Submodule.mem_one.2 ⟨1, map_one _⟩, zero_mem _]
  -- so the multiplier `c = h (g x) (g y)` of any `g` in the stabilizer lies in `R`
  have key {g : H.form.doubled.similitudeGroup F}
      (hg : g ∈ H.siegelLatticeStabilizer hσ (Submodule.span R (Set.range b)) F) :
      ∃ r, algebraMap R E r = algebraMap F E ((g : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 : F) := by
    have h := Submodule.mem_one.1 <| doubled_apply_mem_one_of_mem_siegelLattice
      (apply_mem_siegelLattice hg hx) (apply_mem_siegelLattice hg hy)
    rwa [LinearMap.mem_similitudeGroup_iff.1 g.property, hxy, Units.smul_def,
      ← Algebra.algebraMap_eq_smul_one] at h
  obtain ⟨r, hr⟩ := key hg
  obtain ⟨r', hr'⟩ := key (inv_mem hg)
  refine ⟨.mkOfMulEqOne r r' (IsFractionRing.injective R E ?_), hr⟩
  rw [map_mul, hr, hr', ← map_mul, map_one]
  exact (congrArg (algebraMap F E) (Units.mul_inv _)).trans (map_one _)

omit [RingHomInvPair σ σ] in
/-- **On `P ∩ K` the determinant of the restriction to the diagonal is a unit.** For an element `p`
of the Siegel parabolic stabilizing `Λ(L)`, the restriction `Δ(p)` to the diagonal stabilizes `L`,
so its determinant is the image of a unit of `R`. -/
theorem exists_units_algebraMap_eq_det_siegelDiagHom
    {hσ : ∀ r : R, σ (algebraMap R E r) ∈ (1 : Submodule R E)} {L : Submodule R V}
    [L.IsFullLattice E] {p : H.form.siegelParabolic F}
    (hp : Subgroup.inclusion (H.form.siegelParabolic_le F) p ∈ H.siegelLatticeStabilizer hσ L F) :
    ∃ u : Rˣ, algebraMap R E u =
      LinearMap.det (H.form.siegelDiagHom F p : Module.End E V) := by
  have := Submodule.IsFullLattice.free_of_isBezout E L
  have key {p : H.form.siegelParabolic F} (hp : Subgroup.inclusion (H.form.siegelParabolic_le F) p ∈
      H.siegelLatticeStabilizer hσ L F) :
      ∃ r, algebraMap R E r = LinearMap.det (H.form.siegelDiagHom F p : Module.End E V) := by
    have hL (y : V) (hy : y ∈ L) : H.form.siegelDiagHom F p y ∈ L := by
      have h := apply_mem_siegelLattice hp (diag_mem_siegelLattice_iff.2 hy)
      rw [Subgroup.coe_inclusion, LinearMap.siegelDiagHom_apply_diag] at h
      exact diag_mem_siegelLattice_iff.1 h
    exact ⟨_, (LinearMap.det_eq_algebraMap_det_of_isFullLattice _
      (((H.form.siegelDiagHom F p : Module.End E V).restrictScalars R).restrict hL)
      fun _ ↦ rfl).symm⟩
  obtain ⟨r, hr⟩ := key hp
  obtain ⟨r', hr'⟩ := key (p := p⁻¹) (by rw [map_inv]; exact inv_mem hp)
  refine ⟨.mkOfMulEqOne r r' (IsFractionRing.injective R E ?_), hr⟩
  rw [map_mul, hr, hr', ← LinearEquiv.coe_det, ← LinearEquiv.coe_det, ← Units.val_mul, ← map_mul,
    ← map_mul, mul_inv_cancel, map_one, map_one, map_one, Units.val_one]

end Iwasawa

end TauCeti.SignedHermitianSpace
