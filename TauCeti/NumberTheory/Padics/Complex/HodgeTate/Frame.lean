/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.LinearIndependent.Restrict
import TauCeti.LinearAlgebra.PerfectPairing.Basis

/-!
# Hodge–Tate row and column frames and twisted dual pairings

Building on `TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump` and
`Module.Basis.semilinearMapEquivFun`, we construct bases of Hodge–Tate semilinear maps and compute
Hodge–Tate jump multisets from invertible row and column Hodge–Tate frames, and deduce the
twisted-duality law for Hodge–Tate jumps under a perfect pairing:

* `PadicComplex.exists_basis_hodgeTateMaps_of_rows`: an invertible matrix `Q` over `ℂ_[p]`
  satisfying the row Hodge–Tate equation `Q · γ(ρ g) = diag (χ(j g) ^ (-k i)) · j g • Q` near `1`
  in a finite `R`-basis `e` of `T` yields a `ℂ_[p]`-basis `b` of `T →ₛₗ[γ] ℂ_[p]` with
  `b i ∈ hodgeTateMaps j ρ γ (k i)` and `b i (e l) = Q i l`, whenever every scalar `γ r` is
  eventually fixed near `1`.
* `PadicComplex.hasHodgeTateJumps_of_rows`: when `Set.range j ∈ 𝓝 1` and every scalar `γ r` is
  eventually fixed near `1`, such a row frame in a finite `R`-basis `e` computes the Hodge–Tate
  jump multiset as `Finset.univ.val.map k`.
* `PadicComplex.IsHodgeTateFrame`, `PadicComplex.exists_basis_hodgeTateMaps_of_cols`, and
  `PadicComplex.hasHodgeTateJumps_of_cols`: an invertible column Hodge–Tate frame `P` of weights
  `k` in a finite `R`-basis `e` of `T` (satisfying
  `γ(ρ g) *ᵥ (j g • P.col i) = χ(j g) ^ (-k i) • P.col i` near `1`) yields, whenever every scalar
  `γ r` is eventually fixed near `1`, a `ℂ_[p]`-basis `b` of `T →ₛₗ[γ] ℂ_[p]` with
  `b i ∈ hodgeTateMaps j ρ γ (k i)` and `b i (e l) = P⁻¹ i l`; when `Set.range j ∈ 𝓝 1`, the jump
  multiset is `Finset.univ.val.map k`.
* `PadicComplex.mem_hodgeTateMaps_iff_repr` and `PadicComplex.hodgeTateMapsEquivPi`: given a
  finite `ℂ_[p]`-basis `b` of `T →ₛₗ[γ] ℂ_[p]` of Hodge–Tate maps of weights `k`, a semilinear
  map `f` lies in `hodgeTateMaps j ρ γ v` iff its `b`-coordinates lie in `twistSpace j (v - k i)`,
  yielding a `PadicAlgCl p`-linear equivalence
  `hodgeTateMaps j ρ γ v ≃ₗ[PadicAlgCl p] ∀ i, twistSpace j (v - k i)` without assuming
  `Set.range j ∈ 𝓝 1`.
* `PadicComplex.exists_basis_hodgeTateMaps_of_pairing`,
  `PadicComplex.hasHodgeTateJumps_of_pairing`, and `PadicComplex.hodgeTateJump_eq_of_pairing`:
  when `ρ` admits a column Hodge–Tate frame `P` of weights `k` in a finite `R`-basis `e`, scalars
  `γ r` are eventually fixed near `1`, and `b : T' ≃ₗ[R] (T →ₗ[R] R)` is a perfect pairing
  satisfying pointwise `b (σ g x) (ρ g y) = a g • b x y` with `γ (a g) = χ(j g) ^ c` near `1`,
  `T' →ₛₗ[γ] ℂ_[p]` admits a `ℂ_[p]`-basis of Hodge–Tate maps of weights `-c - k i` taking
  `b.symm (e.dualBasis l)` to `P l i` and satisfies
  `hodgeTateJump j σ γ u = hodgeTateJump j ρ γ (-u - c)`; when `Set.range j ∈ 𝓝 1`, `σ` has jump
  multiset `Finset.univ.val.map (fun i ↦ -c - k i)`.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994).
* O. Brinon and B. Conrad, *CMI summer school notes on `p`-adic Hodge theory* (2009), §2.
* Adapted and generalized from `grh/src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC):
  `New.Period.IsHodgeTateFrame`, `New.Period.hasJumps_of_rows`, `New.Period.jump_eq_of_pairing`.
-/

public section

open Topology Filter Module Matrix

namespace PadicComplex

section Frame

variable {p : ℕ} [Fact p.Prime] {Γ R T ι : Type*} [Monoid Γ] [CommSemiring R] [AddCommMonoid T]
  [Module R T] [Fintype ι] [DecidableEq ι]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {γ : R →+* ℂ_[p]}

/-- If `e` is a finite `R`-basis of `T`, every scalar `γ r` is eventually fixed by `j g` near `1`,
and `Q` is an invertible matrix over `ℂ_[p]` satisfying
`(Q * ((ρ g).toMatrix e e).map γ) i l = twist (-k i) (j g).toRingEquiv * j g • Q i l` near `1`,
then the rows of `Q` define a `ℂ_[p]`-basis `b` of `T →ₛₗ[γ] ℂ_[p]` with
`b i ∈ hodgeTateMaps j ρ γ (k i)` and `b i (e l) = Q i l`. -/
theorem exists_basis_hodgeTateMaps_of_rows (e : Basis ι R T)
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    {Q : Matrix ι ι ℂ_[p]} (hQ : IsUnit Q) {k : ι → ℤ}
    (h_rows : ∀ᶠ g in comap j (𝓝 1), ∀ i l : ι,
      (Q * ((ρ g).toMatrix e e).map γ) i l = twist (-k i) (j g).toRingEquiv * j g • Q i l) :
    ∃ b : Basis ι ℂ_[p] (T →ₛₗ[γ] ℂ_[p]),
      (∀ i : ι, b i ∈ hodgeTateMaps j ρ γ (k i)) ∧ ∀ i l : ι, b i (e l) = Q i l := by
  classical
  let b : Basis ι ℂ_[p] (T →ₛₗ[γ] ℂ_[p]) :=
    (basisOfPiSpaceOfLinearIndependent (Matrix.linearIndependent_rows_of_isUnit hQ)).map
      (e.semilinearMapEquivFun ℂ_[p] γ).symm
  have hval (i l : ι) : b i (e l) = Q i l := by
    simpa only [b, Basis.map_apply, coe_basisOfPiSpaceOfLinearIndependent, Matrix.row_apply] using
      e.semilinearMapEquivFun_symm_apply_basis ℂ_[p] γ (Q.row i) l
  refine ⟨b, fun i ↦ ?_, hval⟩
  refine mem_hodgeTateMaps_of_span e.span_eq hγ ?_
  rintro _ ⟨l, rfl⟩
  filter_upwards [h_rows] with g hg
  rw [← e.sum_repr (ρ g (e l)), map_sum]
  simp_rw [← LinearMap.toMatrix_apply e e (ρ g), map_smulₛₗ, smul_eq_mul, hval, mul_comm (γ _)]
  simpa only [Matrix.mul_apply, Matrix.map_apply] using hg i l

/-- Under `Set.range j ∈ 𝓝 1`, if `e` is a finite `R`-basis of `T`, every scalar `γ r` is
eventually fixed by `j g` near `1`, and `Q` is an invertible matrix over `ℂ_[p]` satisfying the
row Hodge–Tate equation `(Q * ((ρ g).toMatrix e e).map γ) i l =
twist (-k i) (j g).toRingEquiv * j g • Q i l` near `1` (as in
`exists_basis_hodgeTateMaps_of_rows`), then `HasHodgeTateJumps j ρ γ (Finset.univ.val.map k)`. -/
theorem hasHodgeTateJumps_of_rows (hj : Set.range j ∈ 𝓝 1) (e : Basis ι R T)
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    {Q : Matrix ι ι ℂ_[p]} (hQ : IsUnit Q) {k : ι → ℤ}
    (h_rows : ∀ᶠ g in comap j (𝓝 1), ∀ i l : ι,
      (Q * ((ρ g).toMatrix e e).map γ) i l = twist (-k i) (j g).toRingEquiv * j g • Q i l) :
    HasHodgeTateJumps j ρ γ (Finset.univ.val.map k) := by
  obtain ⟨b, hb, -⟩ := exists_basis_hodgeTateMaps_of_rows e hγ hQ h_rows
  exact hasHodgeTateJumps_of_basis hj b hb

/-- An invertible matrix `P` over `ℂ_[p]` is a column Hodge–Tate frame of weights `k` for `ρ` in
a finite `R`-basis `e` of `T` if `((ρ g).toMatrix e e).map γ *ᵥ (j g • P.col i) =
twist (-k i) (j g).toRingEquiv • P.col i` holds eventually near `1` for every `i`. -/
def IsHodgeTateFrame (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
    (ρ : Representation R Γ T) (γ : R →+* ℂ_[p])
    (e : Basis ι R T) (P : Matrix ι ι ℂ_[p]) (k : ι → ℤ) : Prop :=
  IsUnit P ∧ ∀ᶠ g in comap j (𝓝 1), ∀ i : ι,
    ((ρ g).toMatrix e e).map γ *ᵥ (j g • P.col i) = twist (-k i) (j g).toRingEquiv • P.col i

/-- Characterization of `IsHodgeTateFrame` in terms of invertibility of `P` and the eventual
column equation near `1`. -/
theorem isHodgeTateFrame_iff (e : Basis ι R T) (P : Matrix ι ι ℂ_[p]) (k : ι → ℤ) :
    IsHodgeTateFrame j ρ γ e P k ↔
      IsUnit P ∧ ∀ᶠ g in comap j (𝓝 1), ∀ i : ι,
        ((ρ g).toMatrix e e).map γ *ᵥ (j g • P.col i) =
          twist (-k i) (j g).toRingEquiv • P.col i :=
  (Iff.rfl)

/-- If `e` is a finite `R`-basis of `T`, every scalar `γ r` is eventually fixed by `j g` near `1`,
and `P` is a column Hodge–Tate frame of weights `k` for `ρ` in `e` (`IsHodgeTateFrame`),
then the rows of `P⁻¹` define a `ℂ_[p]`-basis `b` of `T →ₛₗ[γ] ℂ_[p]` with
`b i ∈ hodgeTateMaps j ρ γ (k i)` and `b i (e l) = P⁻¹ i l`. -/
theorem exists_basis_hodgeTateMaps_of_cols {e : Basis ι R T}
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k) :
    ∃ b : Basis ι ℂ_[p] (T →ₛₗ[γ] ℂ_[p]),
      (∀ i : ι, b i ∈ hodgeTateMaps j ρ γ (k i)) ∧ ∀ i l : ι, b i (e l) = P⁻¹ i l := by
  obtain ⟨hP, h_cols⟩ := (isHodgeTateFrame_iff e P k).mp hP
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hQ : IsUnit P⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hP
  refine exists_basis_hodgeTateMaps_of_rows e hγ hQ ?_
  filter_upwards [h_cols] with g hg i l
  let φ := MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ℂ_[p] (j g)
  let A : Matrix ι ι ℂ_[p] := ((ρ g).toMatrix e e).map γ
  let D : Matrix ι ι ℂ_[p] := Matrix.diagonal fun r ↦ twist (-k r) (j g).toRingEquiv
  have hAP : A * P.map φ = P * D := by
    ext m r
    have hcol : (P.map φ).col r = j g • P.col r := by
      ext k
      simp [φ]
    have hmulVec : (A * P.map φ) m r = (A *ᵥ (j g • P.col r)) m := by
      rw [← hcol, ← Matrix.col_mul_eq_mulVec_col, Matrix.col_apply]
    rw [hmulVec, hg r, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
      Matrix.mul_diagonal, mul_comm (P m r)]
  have hPmap : P.map φ * P⁻¹.map φ = 1 := by
    simpa [IsUnit.unit_spec] using Matrix.GeneralLinearGroup.coe_map_mul_map_inv (f := φ) hP.unit
  have hQA : P⁻¹ * A = D * P⁻¹.map φ := by
    calc P⁻¹ * A
        = P⁻¹ * A * (P.map φ * P⁻¹.map φ) := by rw [hPmap, Matrix.mul_one]
      _ = (P⁻¹ * (A * P.map φ)) * P⁻¹.map φ := by simp only [Matrix.mul_assoc]
      _ = D * P⁻¹.map φ := by rw [hAP, Matrix.nonsing_inv_mul_cancel_left _ _ hdet]
  simpa only [A, D, φ, Matrix.diagonal_mul, Matrix.map_apply,
    MulSemiringAction.toRingHom_apply] using congrFun (congrFun hQA i) l

/-- Under `Set.range j ∈ 𝓝 1`, if `e` is a finite `R`-basis of `T`, every scalar `γ r` is
eventually fixed by `j g` near `1`, and `P` is a column Hodge–Tate frame of weights `k` for `ρ`
in `e` (`IsHodgeTateFrame`), then `HasHodgeTateJumps j ρ γ (Finset.univ.val.map k)`. -/
theorem hasHodgeTateJumps_of_cols (hj : Set.range j ∈ 𝓝 1) {e : Basis ι R T}
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k) :
    HasHodgeTateJumps j ρ γ (Finset.univ.val.map k) := by
  obtain ⟨b, hb, -⟩ := exists_basis_hodgeTateMaps_of_cols hγ hP
  exact hasHodgeTateJumps_of_basis hj b hb

end Frame

section BasisCoords

variable {p : ℕ} [Fact p.Prime] {Γ R T ι : Type*} [Monoid Γ] [CommSemiring R] [AddCommMonoid T]
  [Module R T] [Finite ι]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {γ : R →+* ℂ_[p]}

/-- Given a finite `ℂ_[p]`-basis `b` of `T →ₛₗ[γ] ℂ_[p]` with `b i ∈ hodgeTateMaps j ρ γ (k i)`,
a semilinear map `f : T →ₛₗ[γ] ℂ_[p]` lies in `hodgeTateMaps j ρ γ v` iff each coordinate
`b.repr f i` lies in `twistSpace j (v - k i)`. -/
theorem mem_hodgeTateMaps_iff_repr {b : Basis ι ℂ_[p] (T →ₛₗ[γ] ℂ_[p])} {k : ι → ℤ}
    (hb : ∀ i : ι, b i ∈ hodgeTateMaps j ρ γ (k i)) {v : ℤ} {f : T →ₛₗ[γ] ℂ_[p]} :
    f ∈ hodgeTateMaps j ρ γ v ↔ ∀ i : ι, b.repr f i ∈ twistSpace j (v - k i) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hfx (x : T) : f x = ∑ i, b.repr f i * b i x := by
    conv_lhs => rw [← b.sum_repr f]
    simp [-Basis.sum_repr]
  constructor
  · intro hf i
    rw [mem_twistSpace]
    let L : (T →ₛₗ[γ] ℂ_[p]) →ₗ[ℂ_[p]] T → ℂ_[p] :=
      { toFun := (⇑), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    obtain ⟨s, hs⟩ := (b.linearIndependent.map' L
      (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)).exists_finset_linearIndependent_restrict
    have hev := s.eventually_all.mpr fun x _ ↦
      ((mem_hodgeTateMaps.mp hf) x).and
        (Filter.eventually_all.mpr fun r ↦ (mem_hodgeTateMaps.mp (hb r)) x)
    filter_upwards [hev] with g hg
    set σ := j g
    let α : ι → ℂ_[p] := fun r ↦
      b.repr f r * twist (-k r) σ.toRingEquiv - twist (-v) σ.toRingEquiv * σ • b.repr f r
    have hrel : ∀ x ∈ s, ∑ r, (σ⁻¹ • α r) * b r x = 0 := fun x hx ↦ by
      obtain ⟨h₁, h₂⟩ := hg x hx
      rw [← smul_eq_zero_iff_eq σ, Finset.smul_sum]
      simp only [smul_mul', smul_inv_smul, α, sub_mul, Finset.sum_sub_distrib]
      rw [hfx (ρ g x), hfx x, Finset.smul_sum, Finset.mul_sum] at h₁
      simp only [h₂, smul_mul', mul_assoc] at h₁ ⊢
      exact sub_eq_zero.mpr h₁
    have heq : b.repr f i * twist (-k i) σ.toRingEquiv =
        twist (-v) σ.toRingEquiv * σ • b.repr f i :=
      sub_eq_zero.mp <| (smul_eq_zero_iff_eq σ⁻¹).mp <|
        Fintype.linearIndependent_iff.mp hs (fun r ↦ σ⁻¹ • α r)
          (funext fun x : s ↦ by simpa [L, Finset.sum_apply] using hrel x x.property) i
    rw [sub_eq_add_neg, twist_add]
    linear_combination -(σ • b.repr f i) * twist_mul_twist_neg v σ.toRingEquiv -
      twist v σ.toRingEquiv * heq
  · intro hc
    refine mem_hodgeTateMaps.mpr fun x ↦ ?_
    have hbx := Filter.eventually_all.mpr fun i ↦ (mem_hodgeTateMaps.mp (hb i)) x
    filter_upwards [hbx, Filter.eventually_all.mpr fun i ↦ mem_twistSpace.mp (hc i)] with
      g hbg hcg
    rw [hfx (ρ g x), hfx x, Finset.smul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hbg i, smul_mul', hcg i, sub_eq_add_neg, twist_add]
    linear_combination -(b.repr f i * twist (-k i) (j g).toRingEquiv * j g • b i x) *
      twist_neg_mul_twist v (j g).toRingEquiv

/-- Given a finite `ℂ_[p]`-basis `b` of `T →ₛₗ[γ] ℂ_[p]` with `b i ∈ hodgeTateMaps j ρ γ (k i)`,
sending `f` to its `b`-coordinates gives a `PadicAlgCl p`-linear equivalence between
`hodgeTateMaps j ρ γ v` and `∀ i : ι, twistSpace j (v - k i)`. -/
noncomputable def hodgeTateMapsEquivPi {b : Basis ι ℂ_[p] (T →ₛₗ[γ] ℂ_[p])} {k : ι → ℤ}
    (hb : ∀ i : ι, b i ∈ hodgeTateMaps j ρ γ (k i)) (v : ℤ) :
    hodgeTateMaps j ρ γ v ≃ₗ[PadicAlgCl p] ∀ i : ι, twistSpace j (v - k i) where
  toFun f i := ⟨b.repr f.val i, (mem_hodgeTateMaps_iff_repr hb).mp f.property i⟩
  invFun g := ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm fun i ↦ (g i).val),
    (mem_hodgeTateMaps_iff_repr hb).mpr fun i ↦ by simp [(g i).property]⟩
  left_inv f := Subtype.ext (by simp)
  right_inv g := by ext i; simp
  map_add' f g := by ext i; simp
  map_smul' a f := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, SetLike.val_smul]
    rw [← algebraMap_smul ℂ_[p] a f.val, map_smul, Finsupp.coe_smul, Pi.smul_apply,
      algebraMap_smul]

@[simp]
theorem hodgeTateMapsEquivPi_apply {b : Basis ι ℂ_[p] (T →ₛₗ[γ] ℂ_[p])} {k : ι → ℤ}
    (hb : ∀ i : ι, b i ∈ hodgeTateMaps j ρ γ (k i)) (v : ℤ)
    (f : hodgeTateMaps j ρ γ v) (i : ι) :
    ((hodgeTateMapsEquivPi hb v f i : twistSpace j (v - k i)) : ℂ_[p]) = b.repr f.val i := by
  rfl

@[simp]
theorem hodgeTateMapsEquivPi_symm_apply {b : Basis ι ℂ_[p] (T →ₛₗ[γ] ℂ_[p])} {k : ι → ℤ}
    (hb : ∀ i : ι, b i ∈ hodgeTateMaps j ρ γ (k i)) (v : ℤ)
    (g : ∀ i : ι, twistSpace j (v - k i)) :
    ((hodgeTateMapsEquivPi hb v).symm g : T →ₛₗ[γ] ℂ_[p]) =
      b.repr.symm (Finsupp.equivFunOnFinite.symm fun i ↦ (g i : ℂ_[p])) := by
  rfl

end BasisCoords

section Pairing

variable {p : ℕ} [Fact p.Prime] {Γ R T T' ι : Type*} [Monoid Γ] [CommSemiring R]
  [AddCommMonoid T] [Module R T] [AddCommMonoid T'] [Module R T'] [Fintype ι] [DecidableEq ι]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {σ : Representation R Γ T'} {γ : R →+* ℂ_[p]}

/-- If `e` is a finite `R`-basis of `T`, `ρ` admits a column Hodge–Tate frame `P` of weights `k`
in `e`, every scalar `γ r` is eventually fixed by `j g` near `1`, and `b : T' ≃ₗ[R] (T →ₗ[R] R)`
is a perfect pairing satisfying pointwise `b (σ g x) (ρ g y) = a g • b x y` with
`γ (a g) = twist c (j g).toRingEquiv` near `1`, then `T' →ₛₗ[γ] ℂ_[p]` admits a `ℂ_[p]`-basis `d`
with `d i ∈ hodgeTateMaps j σ γ (-c - k i)` and `d i (b.symm (e.dualBasis l)) = P l i`. -/
theorem exists_basis_hodgeTateMaps_of_pairing {e : Basis ι R T}
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k)
    (b : T' ≃ₗ[R] (T →ₗ[R] R)) {a : Γ → R} {c : ℤ}
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a g) = twist c (j g).toRingEquiv)
    (h_equiv : ∀ (x : T') (y : T), ∀ᶠ g in comap j (𝓝 1), b (σ g x) (ρ g y) = a g • b x y) :
    ∃ d : Basis ι ℂ_[p] (T' →ₛₗ[γ] ℂ_[p]),
      (∀ i : ι, d i ∈ hodgeTateMaps j σ γ (-c - k i)) ∧
        ∀ i l : ι, d i (b.symm (e.dualBasis l)) = P l i := by
  obtain ⟨hP, h_cols⟩ := (isHodgeTateFrame_iff e P k).mp hP
  let w : Basis ι R T' := e.dualBasis.map b.symm
  have heq_all : ∀ᶠ g in comap j (𝓝 1), ∀ m r : ι,
      b (σ g (w m)) (ρ g (e r)) = a g • b (w m) (e r) :=
    Filter.eventually_all.mpr fun m ↦ Filter.eventually_all.mpr fun r ↦ h_equiv (w m) (e r)
  have hrows : ∀ᶠ g in comap j (𝓝 1), ∀ i l : ι,
      (Pᵀ * ((σ g).toMatrix w w).map γ) i l =
        twist (-(-c - k i)) (j g).toRingEquiv * j g • Pᵀ i l := by
    filter_upwards [h_cols, h_char, heq_all] with g hg hc heq i l
    set M : Matrix ι ι R := ((σ g).toMatrix w w)ᵀ
    have hmul : M * (ρ g).toMatrix e e = a g • (1 : Matrix ι ι R) :=
      e.transpose_toMatrix_mul_toMatrix_of_pairing b heq
    have hpaired : twist (-k i) (j g).toRingEquiv * (M.map γ *ᵥ P.col i) l =
        twist c (j g).toRingEquiv * j g • P l i := by
      have h1 := congrFun (congrArg (M.map γ *ᵥ ·) (hg i)) l
      have hmap : (a g • (1 : Matrix ι ι R)).map γ = γ (a g) • (1 : Matrix ι ι ℂ_[p]) := by
        ext r s; simp [Matrix.one_apply, apply_ite γ]
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hmul, hmap, Matrix.smul_mulVec,
        Matrix.one_mulVec] at h1
      simpa only [Matrix.mulVec_smul, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, hc] using
        h1.symm
    have hentry : (Pᵀ * ((σ g).toMatrix w w).map γ) i l = (M.map γ *ᵥ P.col i) l := by
      have htr : (M.map γ * P)ᵀ = Pᵀ * ((σ g).toMatrix w w).map γ := by
        rw [Matrix.transpose_mul, ← Matrix.transpose_map, Matrix.transpose_transpose]
      rw [← Matrix.col_mul_eq_mulVec_col, ← htr, Matrix.col_apply, Matrix.transpose_apply]
    rw [hentry, Matrix.transpose_apply, neg_sub, sub_neg_eq_add, twist_add]
    linear_combination twist (k i) (j g).toRingEquiv * hpaired -
      (M.map γ *ᵥ P.col i) l * twist_mul_twist_neg (k i) (j g).toRingEquiv
  obtain ⟨d, hd, hval⟩ := exists_basis_hodgeTateMaps_of_rows w hγ
    (P.isUnit_transpose.mpr hP) hrows
  exact ⟨d, hd, fun i l ↦ by simpa [w] using hval i l⟩

/-- Twisted duality for Hodge–Tate jump multisets: under `Set.range j ∈ 𝓝 1` and the hypotheses
of `exists_basis_hodgeTateMaps_of_pairing`, `σ` has Hodge–Tate jump multiset
`Finset.univ.val.map fun i ↦ -c - k i`. -/
theorem hasHodgeTateJumps_of_pairing (hj : Set.range j ∈ 𝓝 1) {e : Basis ι R T}
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k)
    (b : T' ≃ₗ[R] (T →ₗ[R] R)) {a : Γ → R} {c : ℤ}
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a g) = twist c (j g).toRingEquiv)
    (h_equiv : ∀ (x : T') (y : T), ∀ᶠ g in comap j (𝓝 1), b (σ g x) (ρ g y) = a g • b x y) :
    HasHodgeTateJumps j σ γ (Finset.univ.val.map fun i ↦ -c - k i) := by
  obtain ⟨d, hd, -⟩ := exists_basis_hodgeTateMaps_of_pairing hγ hP b h_char h_equiv
  exact hasHodgeTateJumps_of_basis hj d hd

/-- Twisted duality for individual Hodge–Tate jumps: under the hypotheses of
`exists_basis_hodgeTateMaps_of_pairing`,
`hodgeTateJump j σ γ u = hodgeTateJump j ρ γ (-u - c)`. -/
theorem hodgeTateJump_eq_of_pairing {e : Basis ι R T}
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k)
    (b : T' ≃ₗ[R] (T →ₗ[R] R)) {a : Γ → R} {c : ℤ}
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a g) = twist c (j g).toRingEquiv)
    (h_equiv : ∀ (x : T') (y : T), ∀ᶠ g in comap j (𝓝 1), b (σ g x) (ρ g y) = a g • b x y)
    (u : ℤ) :
    hodgeTateJump j σ γ u = hodgeTateJump j ρ γ (-u - c) := by
  obtain ⟨bρ, hbρ, -⟩ := exists_basis_hodgeTateMaps_of_cols hγ hP
  obtain ⟨bσ, hbσ, -⟩ := exists_basis_hodgeTateMaps_of_pairing hγ hP b h_char h_equiv
  let eρ := hodgeTateMapsEquivPi hbρ (-u - c)
  let eσ := hodgeTateMapsEquivPi hbσ u
  let ecoord : (∀ i : ι, twistSpace j (u - (-c - k i))) ≃ₗ[PadicAlgCl p]
      ∀ i : ι, twistSpace j (-u - c - k i) :=
    LinearEquiv.piCongrRight fun i ↦
      (nonempty_twistSpace_equiv_neg j (u - (-c - k i))).some.trans
        (LinearEquiv.ofEq _ _ (by congr 1; ring))
  rw [hodgeTateJump_def, hodgeTateJump_def]
  exact (eσ.trans (ecoord.trans eρ.symm)).finrank_eq

end Pairing

end PadicComplex
