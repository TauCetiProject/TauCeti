/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Topology.Algebra.Group.Defs
public import TauCeti.Combinatorics.Additive.FreeIntegers
public import TauCeti.Topology.Instances.Matrix.PowMinor
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.Topology.Algebra.Group.Neighborhood
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.Rank.DiagonalPowMinor

/-!
# Killing polynomials of degree `n` force rank `n`

A representation `r : G →* GL N K` of a topological group, killed on a dense set by monic
polynomials of degree `n`, with the diagonal matrices in the `K`-span of its image and a torus with
`n` free weights in the Zariski closure near `1` of a conjugate of its image, has rank `n`; on an
open dense set its monic killing polynomials of degree `n` are its characteristic polynomials.

## Main results

* `MonoidHom.card_eq_and_exists_isOpen_dense_charpoly_eq`: the rank is `n`, and on an open dense
  set the monic killing polynomials of degree `n` are the characteristic polynomials.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/GaloisRep/KillingPolynomials.lean`, declarations `New.card_eq_and_charpoly_eq` and
`New.not_forall_conj_entries_of_diagonal_mem`, from `Gal(Ω/E)`, integer weights and most Frobenius
data to any topological group, weights with unique sums and a dense set. The criterion follows
Boston–Lenstra–Ribet (1991), Harris–Taylor (2001), VII.1.8, Nekovář (2018) and Fayad–Nekovář (2019).
-/

public section

open Matrix Polynomial Function Filter Topology

namespace TauCeti

variable {G N ι K k M : Type*} [Group G]
  [Fintype N] [DecidableEq N] [Fintype ι] [CommRing K] [Field k] [Algebra K k]

/-- Conjugation by `Q` after extension of scalars: `M ↦ Q * M.map (algebraMap K k) * Q⁻¹`. -/
private noncomputable def conjMap (Q : GL N k) : Matrix N N K →ₐ[K] Matrix N N k :=
  (MulSemiringAction.toAlgHom K (Matrix N N k) (ConjAct.toConjAct Q)).comp
    (Algebra.ofId K k).mapMatrix

/-- `conjMap Q A` unfolded. -/
private theorem conjMap_apply (Q : GL N k) (A : Matrix N N K) :
    conjMap Q A = (Q : Matrix N N k) * A.map (algebraMap K k) * (Q⁻¹ : GL N k) := by
  simp [conjMap, ConjAct.units_smul_def, Algebra.ofId]

/-- `GeneralLinearGroup.not_forall_conj_diagonal_single_entries` after extension of scalars: the
conjugates by `Q` of a `K`-subspace `V` containing the diagonal matrices are not all scalar on
the pair `a`, `b`. -/
private theorem not_forall_conjMap_entries (Q : GL N k) {V : Submodule K (Matrix N N K)}
    (h_diag : ∀ v : N → K, diagonal v ∈ V) (a b : N) :
    ¬∀ x ∈ V, conjMap Q x a b = 0 ∧ conjMap Q x a a = conjMap Q x b b := fun h ↦
  GeneralLinearGroup.not_forall_conj_diagonal_single_entries Q a b fun t ↦ by
    -- The diagonal matrix units over `K` map to those over `k`.
    have hd : (diagonal (Pi.single t (1 : K))).map (algebraMap K k) = diagonal (Pi.single t 1) := by
      rw [diagonal_map (map_zero _)]
      congr 1
      ext i
      by_cases hi : i = t <;> simp [hi]
    simpa only [conjMap_apply, hd] using h _ (h_diag (Pi.single t 1))

variable [AddCommMonoid M]

/-- **The torus step.** For `e` free and `c` onto, if the minors of order `m ≤ card ι + 1` of the
torus `diagonal (T ^ e (c j))` times the conjugate of `r x` vanish, then `card ι < m` and the
conjugate of `r x⁻¹` is scalar on each fibre of `c`. -/
private theorem card_lt_and_scalar_on_blocks (r : G →* GL N K) (Q : GL N k) {e : ι → M}
    {c : N → ι} (hc : Surjective c)
    (he : HasNoSmallRelations (Fintype.card ι * (Fintype.card ι + 1) / 2) e) (x : G) {m : ℕ}
    (hm : m ≤ Fintype.card ι + 1)
    (h : ∀ a, (diagonal (fun j ↦ AddMonoidAlgebra.single (e (c j)) (1 : k)) *
      (conjMap Q (r x : Matrix N N K)).map (algebraMap k (AddMonoidAlgebra k M))).powMinor m a =
        0) :
    Fintype.card ι < m ∧ ∀ {a b : N}, c a = c b → a ≠ b →
      conjMap Q (r x⁻¹ : Matrix N N K) a b = 0 ∧
        conjMap Q (r x⁻¹ : Matrix N N K) a a = conjMap Q (r x⁻¹ : Matrix N N K) b b := by
  have h_alg (A : Matrix N N k) : A.map (algebraMap k (AddMonoidAlgebra k M)) =
      A.map AddMonoidAlgebra.singleZeroRingHom := by
    ext; simp [AddMonoidAlgebra.coe_algebraMap]
  have := card_lt_and_inv_scalar_on_blocks_of_powMinor_diagonal_single_eq_zero (e := e)
    (x := Units.map (conjMap (K := K) Q : Matrix N N K →* Matrix N N k) (r x)) hc hm
    (fun α hα β hβ hw ↦ he.eq (Eq.trans hα hβ.symm) (Eq.trans_le hβ ?_) hw)
    (fun a ↦ by rw [Units.coe_map, MonoidHom.coe_ofClass, ← h_alg]; exact h a)
  · simpa only [← map_inv, Units.coe_map, MonoidHom.coe_ofClass] using this
  · rw [Fin.sum_univ_eq_sum_range (fun i ↦ i), Finset.sum_range_id]
    exact Nat.div_le_div_right (by rw [mul_comm]; exact Nat.mul_le_mul (by omega) hm)

variable [TopologicalSpace G]

/-- The torus hypothesis propagates the vanishing of the power minors near `x` to the translate
of the torus by the conjugate of `r x`: apply it to the polynomial `Y ↦ powMinor (Y * B) m a`
with `B = Q⁻¹ * conjMap Q (r x)`. -/
private theorem powMinor_torus_eq_zero [IsTopologicalGroup G] (r : G →* GL N K) (Q : GL N k)
    {D : Matrix N N (AddMonoidAlgebra k M)}
    (h_torus : ∀ h : MvPolynomial (N × N) k,
      (∀ᶠ g in 𝓝 1, MvPolynomial.aeval
        (uncurry ((Q : Matrix N N k) * (r g : Matrix N N K).map (algebraMap K k))) h = 0) →
      MvPolynomial.aeval
        (uncurry (D * (Q : Matrix N N k).map (algebraMap k (AddMonoidAlgebra k M)))) h = 0)
    (x : G) {m : ℕ} (h : ∀ᶠ g in 𝓝 x, ∀ a, (conjMap Q (r g : Matrix N N K)).powMinor m a = 0)
    (a : Fin m → N × N) :
    (D * (conjMap Q (r x : Matrix N N K)).map (algebraMap k (AddMonoidAlgebra k M))).powMinor m a =
      0 := by
  set B : Matrix N N k := (Q⁻¹ : GL N k) * conjMap Q (r x : Matrix N N K)
  rw [← map_mul_right_nhds_one x, eventually_map] at h
  have h_poly := h_torus ((mvPolynomialX N N k * B.map MvPolynomial.C).powMinor m a) <|
    h.mono fun g hg ↦ by
      have h_eq : (Q : Matrix N N k) * (r g : Matrix N N K).map (algebraMap K k) * B =
          conjMap Q (r (g * x) : Matrix N N K) := by
        rw [map_mul, Units.val_mul, map_mul, conjMap_apply Q (r g : Matrix N N K)]
        simp [B, mul_assoc]
      rw [aeval_powMinor_mvPolynomialX_mul]
      simpa [h_eq] using hg a
  rw [aeval_powMinor_mvPolynomialX_mul, mul_assoc, ← Matrix.map_mul] at h_poly
  simpa [B, ← mul_assoc] using h_poly

variable [UniqueSums M]

variable [TopologicalSpace k] [IsTopologicalRing k] [T1Space k]

/-- **Killing polynomials of degree `n` force rank `n`.** Let `K → k` be injective with `k` a
topological field and `r : G →* GL N K` continuous over `k`, whose image has `K`-span containing
the diagonal matrices. Assume that on a dense set of `g` a monic polynomial of degree
`n = Fintype.card ι` kills `r g`, that the weights `e : ι → M` have no small relations up to
`n (n + 1) / 2` and occur among the `κ j`, and that for some `Q ∈ GL N k` every polynomial in the
entries vanishing at `Q * r g` for all `g` near `1` vanishes at `diagonal (T ^ κ j) * Q` over
`k[M]`. Then `N` has `n` elements, and on an open dense set each such polynomial is the charpoly. -/
theorem _root_.MonoidHom.card_eq_and_exists_isOpen_dense_charpoly_eq [IsTopologicalGroup G]
    [FaithfulSMul K k] (r : G →* GL N K)
    (hr : Continuous fun g ↦ (r g : Matrix N N K).map (algebraMap K k))
    (h_span : ∀ v : N → K,
      diagonal v ∈ Submodule.span K (Set.range fun g ↦ (r g : Matrix N N K)))
    (h_kill : Dense {g | ∃ P : K[X], P.IsMonicOfDegree (Fintype.card ι) ∧
      aeval (r g : Matrix N N K) P = 0})
    {e : ι → M} (he : HasNoSmallRelations (Fintype.card ι * (Fintype.card ι + 1) / 2) e)
    {κ : N → M} (hκ : ∀ i, e i ∈ Set.range κ) (Q : GL N k)
    (h_torus : ∀ h : MvPolynomial (N × N) k,
      (∀ᶠ g in 𝓝 1, MvPolynomial.aeval
        (uncurry ((Q : Matrix N N k) * (r g : Matrix N N K).map (algebraMap K k))) h = 0) →
      MvPolynomial.aeval (uncurry (diagonal (fun j ↦ AddMonoidAlgebra.single (κ j) (1 : k)) *
        (Q : Matrix N N k).map (algebraMap k (AddMonoidAlgebra k M)))) h = 0) :
    Fintype.card N = Fintype.card ι ∧ ∃ U : Set G, IsOpen U ∧ Dense U ∧
      ∀ g ∈ U, ∀ P : K[X], P.IsMonicOfDegree (Fintype.card N) →
        aeval (r g : Matrix N N K) P = 0 → (r g : Matrix N N K).charpoly = P := by
  set n := Fintype.card ι
  have he_inj : Injective e := by
    cases isEmpty_or_nonempty ι
    · exact injective_of_subsingleton e
    · have : 0 < n := Fintype.card_pos
      exact he.injective ((Nat.le_div_iff_mul_le two_pos).2 (by nlinarith))
  have hZ := isClosed_setOf_forall_powMinor_eq_zero (f := fun g ↦ conjMap Q (r g : Matrix N N K))
    (by simp only [conjMap_apply]
        exact (continuous_const.matrix_mul hr).matrix_mul continuous_const)
  -- The minors of order `n + 1` vanish where `h_kill` holds, hence everywhere by density.
  have h_sub : {g | ∃ P : K[X], P.IsMonicOfDegree n ∧ aeval (r g : Matrix N N K) P = 0} ⊆
      {g | ∀ a, (conjMap Q (r g : Matrix N N K)).powMinor (n + 1) a = 0} :=
    fun _ ⟨P, hP, h_root⟩ ↦ powMinor_eq_zero_of_aeval_eq_zero (p := P.map (algebraMap K k))
      (hP.monic.map _).ne_zero (by rw [aeval_map_algebraMap, aeval_algHom_apply, h_root, map_zero])
      (by rw [hP.monic.natDegree_map, hP.natDegree_eq]; omega)
  have h_all (x : G) : ∀ᶠ g in 𝓝 x, ∀ a,
      (conjMap Q (r g : Matrix N N K)).powMinor (n + 1) a = 0 :=
    .of_forall fun g ↦ (hZ (n + 1)).closure_subset (h_kill.mono h_sub g)
  -- On the torus itself this writes the exponents as `κ = e ∘ c` with `c` onto.
  obtain ⟨c, hc, rfl⟩ :=
      exists_surjective_comp_eq_of_powMinor_diagonal_single_eq_zero he_inj hκ fun a ↦ by
    have h := powMinor_torus_eq_zero r Q h_torus 1 (h_all 1) a
    rwa [map_one, Units.val_one, map_one, ← RingHom.mapMatrix_apply, map_one, mul_one] at h
  -- On a fibre of `c` the conjugates of all `r g`, hence of their span, are scalar.
  have hc_inj : Injective c := fun a b hab ↦ by_contra fun hne ↦ by
    refine not_forall_conjMap_entries Q h_span a b fun x hx ↦ ?_
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨g, rfl⟩ := hx
      simpa only [inv_inv] using (card_lt_and_scalar_on_blocks r Q hc he g⁻¹ le_rfl
        (powMinor_torus_eq_zero r Q h_torus _ (h_all _))).2 hab hne
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp [h₁.1, h₂.1, h₁.2, h₂.2]
    | smul _ _ _ h => simp [h.1, h.2]
  have hN : Fintype.card N = n := Fintype.card_of_bijective ⟨hc_inj, hc⟩
  refine ⟨hN, {g | ∀ a, (conjMap Q (r g : Matrix N N K)).powMinor (Fintype.card N) a = 0}ᶜ,
    (hZ _).isOpen_compl, dense_iff_inter_open.2 fun V hV ⟨x, hx⟩ ↦ ?_, fun g hg P hP h_root ↦ ?_⟩
  · -- If the minors of order `n` vanished on `V`, the torus step would give `n < n`.
    rw [← Set.sdiff_eq, Set.sdiff_nonempty]
    intro h_sub
    have := (card_lt_and_scalar_on_blocks r Q hc he x (m := Fintype.card N) (by omega)
      (powMinor_torus_eq_zero r Q h_torus x (Filter.mem_of_superset (hV.mem_nhds hx) h_sub))).1
    omega
  · -- Over `k`, a nonzero minor of order `Fintype.card N` makes `P` the characteristic polynomial.
    obtain ⟨a, ha⟩ := not_forall.mp hg
    have h := charpoly_eq_of_aeval_eq_zero_of_powMinor_ne_zero (P := P.map (algebraMap K k))
      ⟨by rw [hP.monic.natDegree_map, hP.natDegree_eq], hP.monic.map _⟩
      (by rw [aeval_map_algebraMap, aeval_algHom_apply, h_root, map_zero]) ha
    rw [conjMap_apply, Matrix.coe_units_inv, charpoly_units_conj, charpoly_map] at h
    exact map_injective _ (FaithfulSMul.algebraMap_injective K k) h

end TauCeti
