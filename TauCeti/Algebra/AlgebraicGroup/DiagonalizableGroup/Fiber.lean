/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.Algebra.MonoidAlgebra.CosetBasis

/-!
# Fibres of isogenies of diagonalizable groups and the tame torus isogeny

## The fibres

Let `p : G →* H` be a homomorphism of commutative groups and `R` a commutative ring. It induces a
homomorphism `D(H) → D(G)` of diagonalizable groups over `R`. A homomorphism `u : G →* R` is an
`R`-point of `D(G)`. This file constructs the coordinate ring `R[H] ⧸ fiberIdeal p u` of the fibre
over `u`. Its points in an `R`-algebra `S` are the homomorphisms `t : H →* S` with `t (p g) = u g`.
If `p` is injective with a finite cokernel, then this ring is a finite free `R`-module of rank
`#(H ⧸ p(G))`, for each `u`.

## The tame torus isogeny

Let `F` be an endomorphism of `G` with `F ^ m = 1` and let `q` be an integer. The homomorphism
`F / q : x ↦ F x / x ^ q` is the map on characters of the homomorphism `t ↦ F(t) t ^ (-q)`. If `G`
is torsion-free and finitely generated and `q ^ m ≠ 1`, then this homomorphism is injective with a
finite cokernel. So `t ↦ F(t) t ^ (-q)` is an isogeny of the split torus `D(G)`, and each equation
`F(t) = t ^ q u` defines a finite free scheme over the base.

This is the isogeny that controls tame parameters: a Frobenius element acts on a tame generator by
the power `q`. The hypothesis `q ^ m ≠ 1` is necessary: for `F = 1` and `q = 1` the equation with
`u = 1` has all points of the torus as solutions.

## Main results

* `TauCeti.DiagonalizableGroup.fiberIdeal` and `TauCeti.DiagonalizableGroup.fiberPointsEquiv`:
  the fibre over a point and its universal property.
* `TauCeti.DiagonalizableGroup.free_quotient_fiberIdeal`,
  `TauCeti.DiagonalizableGroup.finite_quotient_fiberIdeal` and
  `TauCeti.DiagonalizableGroup.finrank_quotient_fiberIdeal`: the fibre of an isogeny is finite and
  free, and its rank is the order of the cokernel on characters.
* `TauCeti.DiagonalizableGroup.exists_comp_eq_of_isAlgClosed`: an isogeny is surjective on points
  in an algebraically closed field.
* `MonoidHom.injective_div_zpowGroupHom` and `MonoidHom.finite_quotient_range_div_zpowGroupHom`:
  the tame torus isogeny on characters.
* `MonoidHom.zpow_sub_one_eq_one_of_map_eq_zpow`: a solution of `F(t) = t ^ q` has order dividing
  `q ^ m - 1`.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Finiteness for Hecke algebras of `p`-adic groups*,
  J. Amer. Math. Soc. 37 (2024), 929–949, Lemmas 2.7–2.9.
-/

public section

open MonoidAlgebra
open scoped TensorProduct

namespace MonoidHom

section Iterate

variable {G A : Type*} [Group G] [Group A] {F : G →* G} {q : ℤ}

/-- If `t (F x) = t x ^ q` for all `x`, then `t (F^[n] x) = t x ^ q ^ n`. -/
theorem map_iterate_eq_zpow_of_map_eq_zpow {t : G →* A} (h : ∀ x, t (F x) = t x ^ q) (n : ℕ)
    (x : G) : t (F^[n] x) = t x ^ q ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih, h, ← zpow_mul, pow_succ']

/-- A solution `t` of the equation `F(t) = t ^ q` has order dividing `q ^ m - 1`, if `F ^ m = 1`. -/
theorem zpow_sub_one_eq_one_of_map_eq_zpow {m : ℕ} (hF : ∀ x, F^[m] x = x) {t : G →* A}
    (h : ∀ x, t (F x) = t x ^ q) (x : G) : t x ^ (q ^ m - 1) = 1 := by
  rw [zpow_sub_one, ← map_iterate_eq_zpow_of_map_eq_zpow h, hF, mul_inv_cancel]

end Iterate

variable {G : Type*} [CommGroup G] {F : G →* G} {m : ℕ} {q : ℤ}

/-- On a torsion-free group, `x ↦ F x / x ^ q` is injective if `F ^ m = 1` and `q ^ m ≠ 1`. -/
theorem injective_div_zpowGroupHom [IsMulTorsionFree G] (hF : ∀ x, F^[m] x = x)
    (hq : q ^ m ≠ 1) : Function.Injective (F / zpowGroupHom q : G →* G) := by
  refine (injective_iff_map_eq_one _).mpr fun x hx ↦ ?_
  have hx' : F x = x ^ q := by simpa [div_eq_one] using hx
  have hn (n : ℕ) : F^[n] x = x ^ q ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_zpow, hx', ← zpow_mul, pow_succ']
  have h1 : x ^ (q ^ m - 1) = 1 := by rw [zpow_sub_one, ← hn, hF, mul_inv_cancel]
  exact (IsMulTorsionFree.zpow_eq_one_iff_left (sub_ne_zero.mpr hq)).mp h1

/-- For a finitely generated group, the cokernel of `x ↦ F x / x ^ q` is finite if `F ^ m = 1` and
`q ^ m ≠ 1`. -/
theorem finite_quotient_range_div_zpowGroupHom [Group.FG G] (hF : ∀ x, F^[m] x = x)
    (hq : q ^ m ≠ 1) : Finite (G ⧸ (F / zpowGroupHom q : G →* G).range) := by
  refine CommGroup.finite_of_fg_isMulTorsion _ fun y ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ y
  refine isOfFinOrder_iff_zpow_eq_one.mpr ⟨q ^ m - 1, sub_ne_zero.mpr hq, ?_⟩
  refine zpow_sub_one_eq_one_of_map_eq_zpow hF (fun z ↦ ?_) x
  rw [← map_zpow, ← div_eq_one, ← map_div]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨z, rfl⟩

end MonoidHom

namespace TauCeti.DiagonalizableGroup

section Fiber

/-- Let `b` be a basis of an `A`-algebra `B` and let `σ : A → R` be a point. Then `B ⧸ (ker σ) B`
has a basis over `R` with the same index set. -/
private theorem nonempty_basis_quotient_map_ker {R A B ι : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] (σ : A →ₐ[R] R)
    (b : Module.Basis ι A B) :
    Nonempty (Module.Basis ι R (B ⧸ (RingHom.ker σ.toRingHom).map (algebraMap A B))) := by
  let I := (RingHom.ker σ.toRingHom).map (algebraMap A B)
  let f : B →ₗ[R] ι →₀ R :=
    Finsupp.mapRange.linearMap σ.toLinearMap ∘ₗ b.repr.toLinearMap.restrictScalars R
  have hf (x : B) (i : ι) : f x i = σ (b.repr x i) := rfl
  have hker : I.restrictScalars R = LinearMap.ker f := by
    ext x
    rw [Submodule.restrictScalars_mem, LinearMap.mem_ker]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hx' : x ∈ RingHom.ker σ.toRingHom • (⊤ : Submodule A B) := by
        rw [Ideal.smul_top_eq_map]
        exact hx
      refine Submodule.smul_induction_on hx' (fun a ha y _ ↦ ?_) fun x y hx hy ↦ by
        rw [map_add, hx, hy, add_zero]
      ext i
      have ha' : σ a = 0 := ha
      rw [hf, map_smul, _root_.smul_apply, smul_eq_mul, map_mul, ha', zero_mul, zero_apply]
    · rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      change b.repr x i • b i ∈ I
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (DFunLike.congr_fun hx i))
  have hsurj : Function.Surjective f :=
    (Finsupp.mapRange_surjective σ (map_zero σ) fun r ↦ ⟨algebraMap R A r, σ.commutes r⟩).comp
      b.repr.surjective
  exact ⟨.ofRepr <| (Submodule.Quotient.restrictScalarsEquiv R I).symm.trans <|
    (Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hsurj)⟩

variable {R G H : Type*} [CommRing R] [CommGroup G] [CommGroup H] (p : G →* H) (u : G →* R)

/-- The ideal of the fibre over the point `u` of `D(G)` of the homomorphism `D(H) → D(G)` with the
map `p` on characters. It is generated by the image of the ideal of the point `u`. -/
noncomputable def fiberIdeal : Ideal (MonoidAlgebra R H) :=
  (RingHom.ker (MonoidAlgebra.lift R R G u).toRingHom).map (mapDomainRingHom R p)

/-- The definition of the ideal of a fibre. -/
theorem fiberIdeal_def :
    fiberIdeal p u =
      (RingHom.ker (MonoidAlgebra.lift R R G u).toRingHom).map (mapDomainRingHom R p) :=
  (rfl)

variable {p u}

/-- A homomorphism of algebras vanishes on the ideal of the fibre over `u` exactly when the
corresponding point is a solution of the equation `t ∘ p = u`. -/
theorem fiberIdeal_le_ker_iff {S : Type*} [Ring S] [Algebra R S]
    {φ : MonoidAlgebra R H →ₐ[R] S} :
    fiberIdeal p u ≤ RingHom.ker φ.toRingHom ↔ ∀ g, φ (single (p g) 1) = algebraMap R S (u g) := by
  rw [fiberIdeal_def, Ideal.map_le_iff_le_comap]
  refine ⟨fun h g ↦ ?_, fun h x hx ↦ ?_⟩
  · have hg : single g 1 - algebraMap R _ (u g) ∈
        RingHom.ker (MonoidAlgebra.lift R R G u).toRingHom := by simp [RingHom.mem_ker]
    have h' : φ (mapDomainRingHom R p (single g 1 - algebraMap R _ (u g))) = 0 := h hg
    rw [map_sub, map_sub, sub_eq_zero] at h'
    have h1 : φ (mapDomainRingHom R p (algebraMap R _ (u g))) = algebraMap R S (u g) :=
      (φ.comp (mapDomainAlgHom R R p)).commutes (u g)
    rw [h1] at h'
    simpa using h'
  · have hcomp : φ.comp (mapDomainAlgHom R R p) =
        (Algebra.ofId R S).comp (MonoidAlgebra.lift R R G u) := by
      ext g
      simpa using h g
    have hx' : MonoidAlgebra.lift R R G u x = 0 := hx
    exact (DFunLike.congr_fun hcomp x).trans (by rw [AlgHom.comp_apply, hx', map_zero])

/-- In the coordinate ring of the fibre over `u`, the image of `x` in `R[G]` is the value of `x` at
the point `u`. -/
theorem mk_mapDomainRingHom_fiberIdeal (x : MonoidAlgebra R G) :
    Ideal.Quotient.mk (fiberIdeal p u) (mapDomainRingHom R p x) =
      algebraMap R _ (MonoidAlgebra.lift R R G u x) := by
  have h := fiberIdeal_le_ker_iff (φ := Ideal.Quotient.mkₐ R (fiberIdeal p u)).mp
    fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hcomp : (Ideal.Quotient.mkₐ R (fiberIdeal p u)).comp (mapDomainAlgHom R R p) =
      (Algebra.ofId R _).comp (MonoidAlgebra.lift R R G u) := by
    ext g
    simpa using h g
  exact DFunLike.congr_fun hcomp x

variable (p u) in
/-- **The points of the fibre.** The points in an `R`-algebra `S` of the fibre over `u` are the
homomorphisms `t : H →* S` with `t (p g) = u g` for all `g`. -/
noncomputable def fiberPointsEquiv (S : Type*) [CommRing S] [Algebra R S] :
    (MonoidAlgebra R H ⧸ fiberIdeal p u →ₐ[R] S) ≃
      {t : H →* S // ∀ g, t (p g) = algebraMap R S (u g)} where
  toFun φ := ⟨(MonoidAlgebra.lift R S H).symm (φ.comp (Ideal.Quotient.mkₐ R _)), by
    intro g
    have h := congrArg φ (mk_mapDomainRingHom_fiberIdeal (p := p) (u := u) (single g 1))
    simpa using h⟩
  invFun t := Ideal.Quotient.liftₐ _ (MonoidAlgebra.lift R S H t.val) fun x hx ↦
    fiberIdeal_le_ker_iff.mpr (by simpa using t.property) hx
  left_inv φ := by
    refine Ideal.Quotient.algHom_ext _ (AlgHom.ext fun x ↦ ?_)
    exact DFunLike.congr_fun ((MonoidAlgebra.lift R S H).apply_symm_apply _) x
  right_inv t := by
    refine Subtype.ext (MonoidHom.ext fun x ↦ ?_)
    exact (MonoidAlgebra.lift_single _ _ _).trans (one_smul R _)

/-- The value of the point of a homomorphism of algebras. -/
@[simp]
theorem fiberPointsEquiv_apply_coe {S : Type*} [CommRing S] [Algebra R S]
    (φ : MonoidAlgebra R H ⧸ fiberIdeal p u →ₐ[R] S) (x : H) :
    (fiberPointsEquiv p u S φ).val x = φ (Ideal.Quotient.mk _ (single x 1)) :=
  (rfl)

/-- The homomorphism of algebras of a point. -/
@[simp]
theorem fiberPointsEquiv_symm_apply_mk_single {S : Type*} [CommRing S] [Algebra R S]
    (t : {t : H →* S // ∀ g, t (p g) = algebraMap R S (u g)}) (x : H) :
    (fiberPointsEquiv p u S).symm t (Ideal.Quotient.mk _ (single x 1)) = t.val x :=
  (MonoidAlgebra.lift_single _ _ _).trans (one_smul R _)

/-- For an injective `p`, the coordinate ring of the fibre has a basis that is indexed by
`H ⧸ p(G)`. It is the base change of the coset basis of `R[H]` over `R[G]`. -/
private theorem nonempty_basis_quotient_fiberIdeal (hp : Function.Injective p) :
    Nonempty (Module.Basis (H ⧸ p.range) R (MonoidAlgebra R H ⧸ fiberIdeal p u)) := by
  let _ : Algebra (MonoidAlgebra R G) (MonoidAlgebra R H) := (mapDomainRingHom R p).toAlgebra
  have : IsScalarTower R (MonoidAlgebra R G) (MonoidAlgebra R H) :=
    .of_algebraMap_eq fun x ↦ ((mapDomainAlgHom R R p).commutes x).symm
  exact nonempty_basis_quotient_map_ker (MonoidAlgebra.lift R R G u)
    (TauCeti.MonoidAlgebra.basisCosets R p hp)

/-- The coordinate ring of each fibre of `D(H) → D(G)` is free over the base if the homomorphism on
characters is injective. -/
theorem free_quotient_fiberIdeal (hp : Function.Injective p) :
    Module.Free R (MonoidAlgebra R H ⧸ fiberIdeal p u) :=
  .of_basis (nonempty_basis_quotient_fiberIdeal hp).some

/-- The coordinate ring of each fibre of an isogeny of diagonalizable groups is finite over the
base. -/
theorem finite_quotient_fiberIdeal (hp : Function.Injective p) [Finite (H ⧸ p.range)] :
    Module.Finite R (MonoidAlgebra R H ⧸ fiberIdeal p u) :=
  .of_basis (nonempty_basis_quotient_fiberIdeal hp).some

/-- The rank of each fibre of an isogeny of diagonalizable groups is the order of the cokernel on
characters. -/
theorem finrank_quotient_fiberIdeal [Nontrivial R] (hp : Function.Injective p) :
    Module.finrank R (MonoidAlgebra R H ⧸ fiberIdeal p u) = Nat.card (H ⧸ p.range) :=
  Module.finrank_eq_nat_card_basis (nonempty_basis_quotient_fiberIdeal hp).some

/-- **Isogenies are surjective on geometric points.** Let `K` be algebraically closed and let
`p : G →* H` be injective with a finite cokernel. Then each homomorphism `u : G →* K` has the form
`t ∘ p`. -/
theorem exists_comp_eq_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    (hp : Function.Injective p) [Finite (H ⧸ p.range)] (u : G →* K) :
    ∃ t : H →* K, t.comp p = u := by
  have := free_quotient_fiberIdeal (u := u) hp
  have := finite_quotient_fiberIdeal (u := u) hp
  have : Nontrivial (MonoidAlgebra K H ⧸ fiberIdeal p u) :=
    Module.nontrivial_of_finrank_pos (R := K) <| by
      rw [finrank_quotient_fiberIdeal hp]
      exact Nat.card_pos
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (MonoidAlgebra K H ⧸ fiberIdeal p u)
  let _ := Ideal.Quotient.field M
  let e := AlgEquiv.ofBijective (Algebra.ofId K (_ ⧸ M))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let t := fiberPointsEquiv p u K (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K M))
  exact ⟨t.val, MonoidHom.ext t.property⟩

end Fiber

section TwistedPower

variable {R G : Type*} [CommRing R] [CommGroup G] [Group.FG G] [IsMulTorsionFree G] {F : G →* G}
  {m : ℕ} {q : ℤ}

/-- **The tame torus isogeny.** Let `G` be a finitely generated torsion-free commutative group,
`F ^ m = 1` and `q ^ m ≠ 1`. Then for each point `u` of the torus `D(G)` the scheme of the solutions
`t` of the equation `F(t) = t ^ q u` is finite and free over the base. -/
theorem free_and_finite_quotient_fiberIdeal_div_zpowGroupHom (hF : ∀ x, F^[m] x = x)
    (hq : q ^ m ≠ 1) (u : G →* R) :
    Module.Free R (MonoidAlgebra R G ⧸ fiberIdeal (F / zpowGroupHom q : G →* G) u) ∧
      Module.Finite R (MonoidAlgebra R G ⧸ fiberIdeal (F / zpowGroupHom q : G →* G) u) :=
  have hp := MonoidHom.injective_div_zpowGroupHom hF hq
  have := MonoidHom.finite_quotient_range_div_zpowGroupHom hF hq
  ⟨free_quotient_fiberIdeal hp, finite_quotient_fiberIdeal hp⟩

/-- In an algebraically closed field, the equation `F(t) = t ^ q u` on the torus `D(G)` has a
solution for each `u`, if `F ^ m = 1` and `q ^ m ≠ 1`. -/
theorem exists_map_eq_zpow_mul_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    (hF : ∀ x, F^[m] x = x) (hq : q ^ m ≠ 1) (u : G →* Kˣ) :
    ∃ t : G →* Kˣ, ∀ x, t (F x) = t x ^ q * u x := by
  have := MonoidHom.finite_quotient_range_div_zpowGroupHom hF hq
  obtain ⟨t, ht⟩ := exists_comp_eq_of_isAlgClosed (MonoidHom.injective_div_zpowGroupHom hF hq)
    ((Units.coeHom K).comp u)
  refine ⟨t.toHomUnits, fun x ↦ ?_⟩
  have h : t.toHomUnits (F x / x ^ q) = u x := Units.ext (DFunLike.congr_fun ht x)
  rw [← h, map_div, map_zpow, mul_div_cancel]

end TwistedPower

end TauCeti.DiagonalizableGroup
