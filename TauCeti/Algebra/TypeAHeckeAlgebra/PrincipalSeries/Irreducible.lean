/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.PrincipalSeries.Basic
import TauCeti.Algebra.Algebra.Pi

/-!
# Irreducibility of the regular principal series of the affine Hecke algebra of `GL_n`

Let `K` be a field, `q` a unit of `K` and `t = q²`. Let `ξ` be a family of `n` units of `K` such
that none of the ratios `ξ_i / ξ_j` with `i ≠ j` is `1`, `t` or `t⁻¹`. This file proves that the
principal series of `ξ` is a simple module over the algebra of operators
`TauCeti.LaurentRing.demazureLusztigSubalgebra t n`, the affine Hecke algebra of `GL_n` in its
polynomial representation. The condition is sufficient; what happens at the other `ξ` is not
considered here.

The hypothesis is stated as injectivity of `ξ` and `ξ_i ≠ t ξ_j` for `i ≠ j`: the ratio `t⁻¹` is
excluded by exchanging `i` and `j`.

The proof finds the principal series inside the polynomial representation. As `ξ` is injective, its
`n!` reorderings are distinct points. The Laurent polynomials vanishing at all of them are stable
under the operators, because the value of `T_i f` at a point `x` with `x_i ≠ x_{i+1}` is a
combination of the values of `f` at `x` and at `s_i x`. The quotient of the Laurent ring by them is
the space of functions on the orbit of `ξ`. A nonzero submodule of it contains the indicator
function of some point, since the Laurent polynomials separate the points. It then contains the
indicator functions of all the points, since `T_i` moves the indicator function of `x` to a function
whose value at `s_i x` is a nonzero multiple of `t ξ_a - ξ_b`. So the quotient is simple. The
indicator function of `ξ` itself has weight `ξ`, so the universal property gives a map from the
principal series onto the quotient, and both have dimension `n!`.

## Main results

* `TauCeti.TypeAHeckeAlgebra.PrincipalSeries.isSimpleModule`: the principal series is simple on
  the regular locus.
* `TauCeti.TypeAHeckeAlgebra.PrincipalSeries.exists_smul_eq_iff`: on the regular locus, the joint
  weights of the lattice on the principal series are exactly the reorderings of `ξ`.

## References

* S. Kato, *Irreducibility of principal series representations for Hecke algebras of affine type*,
  J. Fac. Sci. Univ. Tokyo Sect. IA Math. 28 (1981), 929–943, Theorems 2.1 and 2.2.
* I. G. Macdonald, *Affine Hecke Algebras and Orthogonal Polynomials*, Cambridge Tracts in
  Mathematics 157, Cambridge University Press, 2003, §§4.2–4.3.
-/

public section

namespace TauCeti

open BraidGroup LaurentRing

namespace TypeAHeckeAlgebra.PrincipalSeries

variable {K : Type*} [Field K] {n : ℕ}

/-- Let `N` be a maximal submodule of `V` such that `V ⧸ N` has the same finite dimension as an
induced module `P`, and let `v` be a vector which has the inducing character modulo `N`. Then `P` is
isomorphic to `V ⧸ N`. So it is simple, and has a vector of every weight which occurs in `V ⧸ N`. -/
private theorem isSimpleModule_and_exists_smul_eq_of_isCoatom {L B V P E : Type*} [Ring L]
    [Algebra K L] [Ring B] [Algebra K B] [AddCommGroup V] [Module K V] [Module B V]
    [IsScalarTower K B V] [AddCommGroup P] [Module K P] [Module B P] [IsScalarTower K B P]
    [FiniteDimensional K P] [AddCommGroup E] [Module K E] {φ : L →ₐ[K] B} {χ : L →ₐ[K] K}
    {N : Submodule B V} (hN : IsCoatom N) (f : V →ₗ[K] E) (hf : Function.Surjective f)
    (hfN : ∀ v, v ∈ N ↔ f v = 0) (i : CharacterExtension φ χ ≃ₗ[B] P)
    (hdim : Module.finrank K P = Module.finrank K E) {v : V} (hv0 : v ∉ N)
    (hv : ∀ p, φ p • v - χ p • v ∈ N) :
    IsSimpleModule B P ∧ ∀ {χ' : L →ₐ[K] K} {u : V}, u ∉ N → (∀ p, φ p • u - χ' p • u ∈ N) →
      ∃ x : P, x ≠ 0 ∧ ∀ p, φ p • x = χ' p • x := by
  have hsimple : IsSimpleModule B (V ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
  have hmk {χ' : L →ₐ[K] K} {u : V} (hu : ∀ p, φ p • u - χ' p • u ∈ N) (p : L) :
      φ p • N.mkQ u = χ' p • N.mkQ u :=
    (Submodule.Quotient.eq N).mpr (hu p)
  -- The map out of the induced module given by `v` is surjective by simplicity.
  let g : P →ₗ[B] V ⧸ N := CharacterExtension.lift (N.mkQ v) (hmk hv) ∘ₗ i.symm.toLinearMap
  have hg0 : g ≠ 0 := fun h ↦ hv0 <| (Submodule.Quotient.mk_eq_zero N).mp <| by
    simpa [g] using LinearMap.congr_fun h (i (CharacterExtension.gen φ χ))
  have hg : Function.Surjective g := LinearMap.surjective_of_ne_zero hg0
  -- It is injective as both sides have the same dimension.
  have hker : N.restrictScalars K = LinearMap.ker f := Submodule.ext hfN
  let j : (V ⧸ N) ≃ₗ[K] E := (Submodule.Quotient.restrictScalarsEquiv K N).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker ≪≫ₗ f.quotKerEquivOfSurjective hf
  have : FiniteDimensional K (V ⧸ N) := Module.Finite.of_surjective (g.restrictScalars K) hg
  have hinj : Function.Injective g := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := g.restrictScalars K) (hdim.trans j.finrank_eq.symm)).mpr hg
  let e := LinearEquiv.ofBijective g ⟨hinj, hg⟩
  refine ⟨IsSimpleModule.congr e, fun {χ' u} hu0 hu ↦ ⟨e.symm (N.mkQ u), ?_, fun p ↦ ?_⟩⟩
  · simpa using hu0
  · rw [← map_smul, hmk hu, ← algebraMap_smul B, map_smul, algebraMap_smul]

/-- Evaluation of Laurent polynomials at the reorderings of `ξ`. -/
private noncomputable def orbitEval (ξ : Fin n → Kˣ) :
    LaurentRing K (Fin n) →ₐ[K] (Equiv.Perm (Fin n) → K) :=
  AlgHom.pi fun w ↦ aeval (ξ ∘ w)

private theorem orbitEval_apply (ξ : Fin n → Kˣ) (f : LaurentRing K (Fin n))
    (w : Equiv.Perm (Fin n)) : orbitEval ξ f w = aeval (ξ ∘ w) f :=
  rfl

private theorem orbitEval_surjective {ξ : Fin n → Kˣ} (hξ : Function.Injective ξ) :
    Function.Surjective (orbitEval ξ) :=
  AlgHom.surjective_pi_of_injective _ fun _ _ h ↦
    DFunLike.coe_injective (hξ.comp_left (aevalEquiv.injective (by simpa using h)))

/-- The value of `T_i f` at a reordering of `ξ`. -/
private theorem sub_mul_orbitEval_adjDemazureLusztig (t : K) (ξ : Fin n → Kˣ) (i : Fin (n - 1))
    (f : LaurentRing K (Fin n)) (w : Equiv.Perm (Fin n)) :
    ((ξ (w (strand i)) : K) - ξ (w (strandSucc i))) *
        orbitEval ξ (LaurentRing.adjDemazureLusztig t n i f) w =
      (1 - t) * ξ (w (strandSucc i)) * orbitEval ξ f w +
        (t * ξ (w (strand i)) - ξ (w (strandSucc i))) *
          orbitEval ξ f (w * (permCoxeterSystem n).simple i) := by
  have h : LaurentRing.adjDemazureLusztig t n i =
      LaurentRing.demazureLusztig t (strand_ne_strandSucc i) := by
    rw [LaurentRing.adjDemazureLusztig_def]
    exact LaurentRing.demazureLusztig_congr _ (Fin.ext (val_strand i).symm)
      (Fin.ext (val_strandSucc i).symm) _ _
  rw [permCoxeterSystem_simple, transposition_eq_swap, h]
  simpa only [orbitEval_apply, Equiv.Perm.coe_mul, Function.comp_assoc, Function.comp_apply,
    Algebra.algebraMap_self, RingHom.id_apply] using
    sub_mul_aeval_demazureLusztig t (strand_ne_strandSucc i) (ξ ∘ w) f

/-- The Laurent polynomials vanishing at all the reorderings of `ξ`, as a submodule of the
polynomial representation. -/
private noncomputable def orbitKer (t : K) {ξ : Fin n → Kˣ} (hξ : Function.Injective ξ) :
    Submodule (demazureLusztigSubalgebra t n) (LaurentRing K (Fin n)) where
  carrier := {f | orbitEval ξ f = 0}
  zero_mem' := map_zero _
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq] at hf hg ⊢
    rw [map_add, hf, hg, add_zero]
  smul_mem' a f hf := by
    let S : Subalgebra K (Module.End K (LaurentRing K (Fin n))) :=
      { carrier := {b | ∀ f, orbitEval ξ f = 0 → orbitEval ξ (b f) = 0}
        mul_mem' hb hc f hf := hb _ (hc f hf)
        add_mem' hb hc f hf := by rw [LinearMap.add_apply, map_add, hb f hf, hc f hf, add_zero]
        algebraMap_mem' r f hf := by rw [Module.algebraMap_end_apply, map_smul, hf, smul_zero] }
    refine (demazureLusztigSubalgebra_le_iff (S := S)).mpr
      ⟨fun i f hf ↦ funext fun w ↦ ?_, fun p f hf ↦ ?_⟩ a.property f hf
    · have h := sub_mul_orbitEval_adjDemazureLusztig t ξ i f w
      rw [hf, Pi.zero_apply, Pi.zero_apply, mul_zero, mul_zero, add_zero] at h
      refine (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr fun he ↦ ?_)
      exact strand_ne_strandSucc i (w.injective (hξ (Units.ext he)))
    · rw [LinearMap.mulLeft_apply, map_mul, hf, mul_zero]

private theorem mem_orbitKer {t : K} {ξ : Fin n → Kˣ} {hξ : Function.Injective ξ}
    {f : LaurentRing K (Fin n)} : f ∈ orbitKer t hξ ↔ orbitEval ξ f = 0 :=
  Iff.rfl

/-- On the regular locus, a submodule of the polynomial representation containing a Laurent
polynomial which does not vanish at some reordering of `ξ` contains the indicator functions of all
the reorderings. -/
private theorem exists_mem_orbitEval_eq_single {t : K} {ξ : Fin n → Kˣ}
    (hξ : Function.Injective ξ) (ht : ∀ i j, i ≠ j → (ξ i : K) ≠ t * ξ j)
    {J : Submodule (demazureLusztigSubalgebra t n) (LaurentRing K (Fin n))}
    {f : LaurentRing K (Fin n)} (hf : f ∈ J) (hf0 : orbitEval ξ f ≠ 0)
    (w : Equiv.Perm (Fin n)) : ∃ g ∈ J, orbitEval ξ g = Pi.single w 1 := by
  -- Multiplying by an interpolating polynomial isolates one nonzero value.
  have isolate {f : LaurentRing K (Fin n)} (hf : f ∈ J) {v : Equiv.Perm (Fin n)}
      (hv : orbitEval ξ f v ≠ 0) : ∃ g ∈ J, orbitEval ξ g = Pi.single v 1 := by
    obtain ⟨e, he⟩ := orbitEval_surjective hξ (Pi.single v (orbitEval ξ f v)⁻¹)
    refine ⟨LaurentRing.toDemazureLusztigSubalgebra t n e • f, J.smul_mem _ hf, ?_⟩
    rw [toDemazureLusztigSubalgebra_smul, map_mul, he, ← Pi.single_mul_left, inv_mul_cancel₀ hv]
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hf0
  rw [← mul_inv_cancel_left v w]
  refine (permCoxeterSystem n).simple_induction_right
    (p := fun u ↦ ∃ g ∈ J, orbitEval ξ g = Pi.single (v * u) 1) (v⁻¹ * w)
    (by simpa using isolate hf hv) ?_
  -- The generators move the isolated value along the adjacent transpositions.
  rintro u i ⟨g, hg, hgu⟩
  rw [← mul_assoc]
  have hT := LaurentRing.adjDemazureLusztig_mem_demazureLusztigSubalgebra t n i
  refine isolate (J.smul_mem ⟨_, hT⟩ hg) fun h0 ↦ ?_
  have h := sub_mul_orbitEval_adjDemazureLusztig t ξ i g (v * u * (permCoxeterSystem n).simple i)
  -- An element of the algebra of operators acts on the Laurent ring by applying it.
  have h0' : orbitEval ξ (LaurentRing.adjDemazureLusztig t n i g)
      (v * u * (permCoxeterSystem n).simple i) = 0 := h0
  rw [h0', hgu,
    CoxeterSystem.simple_mul_simple_cancel_right, Pi.single_eq_same,
    Pi.single_eq_of_ne
      (by simp [permCoxeterSystem_simple, transposition_eq_swap, strand_ne_strandSucc]),
    mul_zero, mul_zero, zero_add, mul_one, eq_comm, sub_eq_zero, eq_comm] at h
  exact ht _ _ ((Equiv.injective _).ne (strand_ne_strandSucc i).symm) h

private theorem isCoatom_orbitKer {t : K} {ξ : Fin n → Kˣ}
    (hξ : Function.Injective ξ) (ht : ∀ i j, i ≠ j → (ξ i : K) ≠ t * ξ j) :
    IsCoatom (orbitKer t hξ) := by
  refine ⟨fun h ↦ ?_, fun J hJ ↦ Submodule.eq_top_iff'.mpr fun f ↦ ?_⟩
  · have h1 : (1 : LaurentRing K (Fin n)) ∈ orbitKer t hξ := h ▸ Submodule.mem_top
    rw [mem_orbitKer, map_one] at h1
    exact one_ne_zero h1
  · obtain ⟨g, hg, hg0⟩ := exists_mem_notMem_of_lt hJ
    choose e he hew using exists_mem_orbitEval_eq_single hξ ht hg (mt mem_orbitKer.mpr hg0)
    have hsum : ∑ w, orbitEval ξ f w • e w ∈ J := Submodule.sum_mem _ fun w _ ↦
      J.smul_of_tower_mem _ (he w)
    have hsub : f - ∑ w, orbitEval ξ f w • e w ∈ J := hJ.le <| mem_orbitKer.mpr <| by
      rw [map_sub, sub_eq_zero, map_sum]
      funext w
      simp [hew, Finset.sum_apply, Pi.single_apply]
    simpa using add_mem hsub hsum

variable {q : Kˣ} {ξ : Fin n → Kˣ}

/-- On the regular locus, the principal series is the space of functions on the orbit of `ξ`, as a
quotient of the polynomial representation. Hence it is simple, and every point of the orbit is the
weight of some vector. -/
private theorem isSimpleModule_and_exists_smul_eq (hξ : Function.Injective ξ)
    (ht : ∀ i j, i ≠ j → (ξ i : K) ≠ (q : K) ^ 2 * ξ j) :
    IsSimpleModule (demazureLusztigSubalgebra ((q : K) ^ 2) n) (PrincipalSeries ((q : K) ^ 2) ξ) ∧
      ∀ w : Equiv.Perm (Fin n), ∃ v : PrincipalSeries ((q : K) ^ 2) ξ, v ≠ 0 ∧ ∀ p,
        LaurentRing.toDemazureLusztigSubalgebra ((q : K) ^ 2) n p • v = aeval (ξ ∘ w) p • v := by
  choose e he using fun w : Equiv.Perm (Fin n) ↦ orbitEval_surjective hξ (Pi.single w 1)
  have hne (w : Equiv.Perm (Fin n)) : e w ∉ orbitKer ((q : K) ^ 2) hξ := by
    rw [mem_orbitKer, he]
    exact Pi.single_ne_zero_iff.mpr one_ne_zero
  -- The indicator function of a point has the point as its weight.
  have hw (w : Equiv.Perm (Fin n)) (p : LaurentRing K (Fin n)) :
      LaurentRing.toDemazureLusztigSubalgebra ((q : K) ^ 2) n p • e w - aeval (ξ ∘ w) p • e w ∈
        orbitKer ((q : K) ^ 2) hξ := by
    rw [mem_orbitKer, toDemazureLusztigSubalgebra_smul, map_sub, map_mul, map_smul, he]
    funext v
    obtain rfl | hv := eq_or_ne v w
    · simp [orbitEval_apply]
    · simp [hv]
  have hdim : Module.finrank K (PrincipalSeries ((q : K) ^ 2) ξ) =
      Module.finrank K (Equiv.Perm (Fin n) → K) := by
    rw [finrank_eq_factorial, Module.finrank_fintype_fun_eq_card, Fintype.card_perm,
      Fintype.card_fin]
  have h := isSimpleModule_and_exists_smul_eq_of_isCoatom
    (B := demazureLusztigSubalgebra ((q : K) ^ 2) n)
    (isCoatom_orbitKer hξ ht) (orbitEval ξ).toLinearMap (orbitEval_surjective hξ)
    (fun _ ↦ mem_orbitKer) (characterExtensionEquiv ((q : K) ^ 2) ξ) hdim (hne 1) (hw 1)
  exact ⟨h.1, fun w ↦ h.2 (hne w) (hw w)⟩

/-- **The regular principal series is irreducible.** Let `K` be a field and `t = q²`. If the units
`ξ_i` are distinct and `ξ_i ≠ t ξ_j` for `i ≠ j`, that is if no ratio `ξ_i / ξ_j` with `i ≠ j` is
`1`, `t` or `t⁻¹`, then the principal series of `ξ` is a simple module. -/
theorem isSimpleModule (hξ : Function.Injective ξ)
    (ht : ∀ i j, i ≠ j → (ξ i : K) ≠ (q : K) ^ 2 * ξ j) :
    IsSimpleModule (demazureLusztigSubalgebra ((q : K) ^ 2) n)
      (PrincipalSeries ((q : K) ^ 2) ξ) :=
  (isSimpleModule_and_exists_smul_eq hξ ht).1

/-- On the regular locus, the joint weights of the lattice on the principal series of `ξ` are
exactly the reorderings of `ξ`. -/
theorem exists_smul_eq_iff (hξ : Function.Injective ξ)
    (ht : ∀ i j, i ≠ j → (ξ i : K) ≠ (q : K) ^ 2 * ξ j) {χ : Fin n → Kˣ} :
    (∃ v : PrincipalSeries ((q : K) ^ 2) ξ, v ≠ 0 ∧
      ∀ i, LaurentRing.toDemazureLusztigSubalgebra ((q : K) ^ 2) n (X i) • v = (χ i : K) • v) ↔
      ∃ w : Equiv.Perm (Fin n), χ = ξ ∘ w := by
  refine ⟨fun ⟨v, hv0, hv⟩ ↦ exists_perm_of_smul_eq hv0 hv, ?_⟩
  rintro ⟨w, rfl⟩
  obtain ⟨v, hv0, hv⟩ := (isSimpleModule_and_exists_smul_eq hξ ht).2 w
  exact ⟨v, hv0, fun i ↦ by rw [hv, aeval_X]⟩

end TypeAHeckeAlgebra.PrincipalSeries

end TauCeti
