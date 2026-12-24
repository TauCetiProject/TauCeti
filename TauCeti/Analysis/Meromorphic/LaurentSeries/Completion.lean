/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Coefficients
public import TauCeti.Analysis.Meromorphic.Rescale
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.RingTheory.LaurentSeries.Lattice
import TauCeti.RingTheory.LaurentSeries.Multiplication

/-!
# Completing meromorphic germs with a fixed order bound

Complete the space of germs of order at least `b` using the successive order windows.
Laurent expansion identifies the limit with all formal Laurent series of order at least
`b`. Allowing arbitrary integral bounds then recovers the punctured formal expansion.
The comparison carries dilation to formal rescaling and tests horizontal maps and
invertibility on arbitrary representatives of the finite jets.

For the analytic and formal coefficient fields see Ramis, Sauloy
and Zhang, *Local analytic classification of q-difference equations*, §2.1.1.
-/

public noncomputable section

open scoped LaurentSeries
open HahnSeries TauCeti.ModuleTower

namespace TauCeti.meromorphicGerms

variable {K : Type*} [NontriviallyNormedField K] (a : K) (b : ℤ)

/-- The subspace discarded by a jet of length `n` starting at order `b`. -/
def jetFiltration (n : ℕ) : Submodule K (orderGE a b) :=
  (orderGE a (b + n)).comap (orderGE a b).subtype

theorem jetFiltration_antitone : Antitone (jetFiltration a b) :=
  fun _ _ h ↦ Submodule.comap_mono (orderGE_antitone a (by omega))

@[simp]
theorem jetFiltration_zero : jetFiltration a b 0 = ⊤ := by
  simp [jetFiltration]

/-- The transition tower of order windows from `b` to `b + n`. -/
abbrev jetTower := quotients (jetFiltration a b) (jetFiltration_antitone a b)

/-- The coefficient of degree `b + i` on germs of order at least `b`. -/
def jetCoeff (i : ℕ) : orderGE a b →ₗ[K] K where
  toFun x := (laurentSeries a x.val).coeff (b + i)
  map_add' x y := by simp
  map_smul' c x := by simp [coeff_laurentSeries_smul]

@[simp]
theorem jetCoeff_apply (i : ℕ) (x : orderGE a b) :
    jetCoeff a b i x = (laurentSeries a x.val).coeff (b + i) := by rfl

theorem mem_jetFiltration (n : ℕ) (x : orderGE a b) :
    x ∈ jetFiltration a b n ↔ ∀ k : ℤ, k < b + n → (laurentSeries a x.val).coeff k = 0 := by
  rw [jetFiltration, Submodule.mem_comap, Submodule.subtype_apply, mem_orderGE,
    ← orderTop_laurentSeries, le_orderTop_iff_forall]
  simp only [WithTop.coe_lt_coe]

/-- On a filtration step the next step is exactly the kernel of its first coefficient. -/
theorem jetCoeff_eq_zero_iff (i : ℕ) (x : orderGE a b) (hx : x ∈ jetFiltration a b i) :
    jetCoeff a b i x = 0 ↔ x ∈ jetFiltration a b (i + 1) := by
  rw [jetCoeff_apply, mem_jetFiltration]
  refine ⟨fun h k hk ↦ ?_, fun h ↦ h _ (by omega)⟩
  rcases lt_or_eq_of_le (show k ≤ b + i by omega) with h' | rfl
  · exact (mem_jetFiltration a b i x).mp hx _ h'
  · exact h

theorem exists_jetCoeff_eq (i : ℕ) (z : K) :
    ∃ x ∈ jetFiltration a b i, jetCoeff a b i x = z := by
  let y := monomial a (b + i) z
  refine ⟨⟨y.val, orderGE_antitone a (by omega : b ≤ b + i) y.property⟩, y.property, ?_⟩
  rw [jetCoeff_apply]
  simp [y, laurentSeries_smul_coordinate_zpow]

/-- Completing the order windows allows every sequence of Laurent coefficients. -/
def jetTowerEquiv : (jetTower a b).lim ≃ₗ[K] (ℕ → K) :=
  limQuotientsCoefficientsEquiv (jetFiltration_antitone a b) (N := fun _ ↦ K)
    (jetCoeff a b) (jetFiltration_zero a b) (exists_jetCoeff_eq a b) (jetCoeff_eq_zero_iff a b)

variable {a b}

theorem jetTowerEquiv_of_rep {x : (jetTower a b).lim} {n i : ℕ} (hi : i < n)
    {y : orderGE a b} (hy : quotientsπ _ (jetFiltration_antitone a b) n y =
      (jetTower a b).limπ n x) :
    jetTowerEquiv a b x i = (laurentSeries a y.val).coeff (b + i) := by
  rw [jetTowerEquiv, limQuotientsCoefficientsEquiv_apply]
  exact limQuotientsCoefficients_apply (jetFiltration_antitone a b) (N := fun _ ↦ K) (jetCoeff a b)
    (step_le_ker (jetFiltration_antitone a b) _ (jetCoeff_eq_zero_iff a b)) hi hy

/-- Laurent expansion on the inverse limit of finite jets. -/
def jetLaurentSeries (a : K) (b : ℤ) : (jetTower a b).lim →ₗ[K] K⸨X⸩ where
  toFun x := ⟨fun k ↦ if k < b then 0 else jetTowerEquiv a b x (k - b).toNat, by
    apply Set.IsWF.isPWO
    apply BddBelow.wellFoundedOn_lt
    exact ⟨b, fun k hk ↦ le_of_not_gt fun h ↦ hk (ite_eq_left h)⟩⟩
  map_add' x y := by
    ext k
    simp only [map_add, coeff_add, Pi.add_apply]
    split <;> simp
  map_smul' c x := by
    ext k
    simp only [map_smul, RingHom.id_apply, coeff_smul, Pi.smul_apply]
    split <;> simp

theorem coeff_jetLaurentSeries (x : (jetTower a b).lim) (k : ℤ) :
    (jetLaurentSeries a b x).coeff k =
      if k < b then 0 else jetTowerEquiv a b x (k - b).toNat := by rfl

theorem le_orderTop_jetLaurentSeries (x : (jetTower a b).lim) :
    (b : WithTop ℤ) ≤ (jetLaurentSeries a b x).orderTop := by
  rw [le_orderTop_iff_forall]
  exact fun k hk ↦ (coeff_jetLaurentSeries x k).trans (ite_eq_left (WithTop.coe_lt_coe.mp hk))

/-- The order bound is the only restriction on the formal series obtained in the limit. -/
theorem mem_range_jetLaurentSeries (f : K⸨X⸩) :
    f ∈ LinearMap.range (jetLaurentSeries a b) ↔ (b : WithTop ℤ) ≤ f.orderTop := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    exact le_orderTop_jetLaurentSeries x
  refine ⟨(jetTowerEquiv a b).symm (fun i ↦ f.coeff (b + i)), ?_⟩
  ext k
  rw [coeff_jetLaurentSeries, LinearEquiv.apply_symm_apply]
  split
  · next hk => exact (le_orderTop_iff_forall.mp h k (WithTop.coe_lt_coe.mpr hk)).symm
  · rw [show b + ((k - b).toNat : ℤ) = k by omega]

theorem jetLaurentSeries_injective (a : K) (b : ℤ) :
    Function.Injective (jetLaurentSeries a b) := by
  intro x y he
  apply (jetTowerEquiv a b).injective
  funext n
  have h := congrArg (fun f : K⸨X⸩ ↦ f.coeff (b + n)) he
  simpa [coeff_jetLaurentSeries, not_lt.mpr (Int.natCast_nonneg n)] using h

/-- A representative of the jet of length `n` computes all coefficients below `b + n`. -/
theorem coeff_jetLaurentSeries_of_rep {x : (jetTower a b).lim} {n : ℕ} {y : orderGE a b}
    (hy : quotientsπ _ (jetFiltration_antitone a b) n y = (jetTower a b).limπ n x)
    {k : ℤ} (hk : k < b + n) :
    (jetLaurentSeries a b x).coeff k = (laurentSeries a y.val).coeff k := by
  rw [coeff_jetLaurentSeries]
  split
  · next h =>
      have h0 : y ∈ jetFiltration a b 0 := by simp
      exact ((mem_jetFiltration a b 0 y).mp h0 k (by omega)).symm
  · rw [jetTowerEquiv_of_rep (by omega : (k - b).toNat < n) hy,
      show b + ((k - b).toNat : ℤ) = k by omega]

@[simp]
theorem jetLaurentSeries_toLimQuotients (y : orderGE a b) :
    jetLaurentSeries a b (toLimQuotients _ (jetFiltration_antitone a b) y) =
      laurentSeries a y.val := by
  ext k
  exact coeff_jetLaurentSeries_of_rep (n := (k - b + 1).toNat)
    (by rw [limπ_apply, coe_toLimQuotients_apply]) (by omega)

/-- The completed order lattice is the corresponding formal Laurent lattice. -/
def jetLaurentEquiv (a : K) (b : ℤ) :
    (jetTower a b).lim ≃ₗ[K] LaurentSeries.lattice K K b :=
  (LinearEquiv.ofInjective _ (jetLaurentSeries_injective a b)).trans
    (LinearEquiv.ofEq _ _ (by
      ext f
      exact (mem_range_jetLaurentSeries f).trans LaurentSeries.mem_lattice_iff_le_orderTop.symm))

@[simp]
theorem jetLaurentEquiv_apply (x : (jetTower a b).lim) :
    (jetLaurentEquiv a b x).val = jetLaurentSeries a b x := by rfl

/-- After allowing all lower bounds, every finite family of formal Laurent series
comes from one common completed order lattice. -/
theorem exists_forall_jetLaurentSeries_eq {ι : Type*} [Finite ι] (a : K) (f : ι → K⸨X⸩) :
    ∃ (b : ℤ) (x : ι → (jetTower a b).lim), ∀ i, jetLaurentSeries a b (x i) = f i := by
  obtain ⟨b, hb⟩ := LaurentSeries.exists_forall_mem_lattice K f
  refine ⟨b, fun i ↦ (jetLaurentEquiv a b).symm ⟨f i, hb i⟩, fun i ↦ ?_⟩
  rw [← jetLaurentEquiv_apply, LinearEquiv.apply_symm_apply]

variable (a b) in
/-- Expansion followed by reduction to the formal coefficient window. -/
def laurentJet (n : ℕ) :
    orderGE a b →ₗ[K] LaurentSeries.latticeQuotient K K b (b + n) :=
  let L : orderGE a b →ₗ[K] LaurentSeries.lattice K K b :=
    (jetLaurentEquiv a b).toLinearMap ∘ₗ toLimQuotients _ (jetFiltration_antitone a b)
  Submodule.mkQ _ ∘ₗ L

@[simp]
theorem laurentJet_apply (n : ℕ) (x : orderGE a b) :
    laurentJet a b n x = Submodule.Quotient.mk
      (jetLaurentEquiv a b (toLimQuotients _ (jetFiltration_antitone a b) x)) := by rfl

theorem ker_laurentJet (n : ℕ) :
    LinearMap.ker (laurentJet a b n) = jetFiltration a b n := by
  ext x
  rw [LinearMap.mem_ker, laurentJet_apply, Submodule.Quotient.mk_eq_zero]
  simp only [Submodule.mem_comap, Submodule.subtype_apply, jetLaurentEquiv_apply,
    jetLaurentSeries_toLimQuotients, LaurentSeries.mem_lattice_iff_le_orderTop,
    orderTop_laurentSeries, jetFiltration, mem_orderGE]

/-- The jet of any representative equals the class of the completed Laurent expansion. -/
theorem laurentJet_of_rep {n : ℕ} {x : (jetTower a b).lim} {s : orderGE a b}
    (hs : quotientsπ _ (jetFiltration_antitone a b) n s = (jetTower a b).limπ n x) :
    laurentJet a b n s = Submodule.Quotient.mk (jetLaurentEquiv a b x) := by
  rw [laurentJet_apply, Submodule.Quotient.eq,
    Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub, jetLaurentEquiv_apply,
    jetLaurentSeries_toLimQuotients, jetLaurentEquiv_apply, LaurentSeries.mem_lattice_iff]
  intro k hk
  rw [coeff_sub, sub_eq_zero, coeff_jetLaurentSeries_of_rep hs hk]

/-- Every finite formal jet has a meromorphic representative. -/
theorem laurentJet_surjective (n : ℕ) : Function.Surjective (laurentJet a b n) := by
  intro z
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  let x := (jetLaurentEquiv a b).symm f
  obtain ⟨s, hs⟩ := quotientsπ_surjective _ (jetFiltration_antitone a b) n
    ((jetTower a b).limπ n x)
  exact ⟨s, (laurentJet_of_rep hs).trans (congrArg Submodule.Quotient.mk
    ((jetLaurentEquiv a b).apply_symm_apply f))⟩

/-- At every precision, analytic and formal jets of the same order bound are isomorphic. -/
def laurentJetEquiv (a : K) (b : ℤ) (n : ℕ) :
    (jetTower a b).obj (Opposite.op n) ≃ₗ[K] LaurentSeries.latticeQuotient K K b (b + n) :=
  quotientsLiftEquiv _ (jetFiltration_antitone a b) n (laurentJet a b n)
    (ker_laurentJet n) (laurentJet_surjective n)

@[simp]
theorem laurentJetEquiv_quotientsπ (n : ℕ) (s : orderGE a b) :
    laurentJetEquiv a b n (quotientsπ _ (jetFiltration_antitone a b) n s) =
      laurentJet a b n s := by
  rw [laurentJetEquiv, quotientsLiftEquiv_quotientsπ]

/-- The comparison at precision `n` is reduction of the completed Laurent expansion.
In particular the finite comparisons are compatible with restriction to shorter jets. -/
theorem laurentJetEquiv_limπ (n : ℕ) (x : (jetTower a b).lim) :
    laurentJetEquiv a b n ((jetTower a b).limπ n x) =
      Submodule.Quotient.mk (jetLaurentEquiv a b x) := by
  obtain ⟨s, hs⟩ := quotientsπ_surjective _ (jetFiltration_antitone a b) n
    ((jetTower a b).limπ n x)
  rw [← hs, laurentJetEquiv_quotientsπ, laurentJet_of_rep hs]

variable (q : Kˣ) (b : ℤ)

/-- Dilation of germs restricted to a fixed order bound. -/
def rescaleOrderGE : Module.End K (orderGE (0 : K) b) :=
  (rescale q).toLinearMap.restrict fun x hx ↦ by
    simpa only [AlgEquiv.toLinearMap_apply, mem_orderGE, order_rescale] using hx

@[simp]
theorem rescaleOrderGE_apply (x : orderGE (0 : K) b) :
    (rescaleOrderGE q b x).val = rescale q x.val := by rfl

theorem jetFiltration_le_comap_rescaleOrderGE (n : ℕ) :
    jetFiltration (0 : K) b n ≤ (jetFiltration 0 b n).comap (rescaleOrderGE q b) := by
  intro x hx
  simpa only [Submodule.mem_comap, jetFiltration, Submodule.subtype_apply,
    rescaleOrderGE_apply, mem_orderGE, order_rescale] using hx

/-- Dilation induced by the compatible maps of finite jets. -/
def rescaleJets : Module.End K (jetTower (0 : K) b).lim :=
  limQuotientsMap (τ := RingHom.id K) (jetFiltration_antitone (0 : K) b)
    (jetFiltration_antitone (0 : K) b)
    (rescaleOrderGE q b) (fun n ↦ ⟨n, jetFiltration_le_comap_rescaleOrderGE q b n⟩)

/-- The coefficient of degree `b + i` transforms by the corresponding power of `q`. -/
theorem jetTowerEquiv_rescaleJets (x : (jetTower (0 : K) b).lim) (i : ℕ) :
    jetTowerEquiv 0 b (rescaleJets q b x) i =
      (↑(q ^ (b + i)) : K) * jetTowerEquiv 0 b x i := by
  rw [jetTowerEquiv, limQuotientsCoefficientsEquiv_apply, limQuotientsCoefficientsEquiv_apply,
    rescaleJets]
  let g : K →ₗ[K] K := (↑(q ^ (b + i)) : K) • LinearMap.id
  have h (y : orderGE (0 : K) b) :
      jetCoeff 0 b i (rescaleOrderGE q b y) = g (jetCoeff 0 b i y) := by
    simp [g, laurentSeries_rescale, LaurentSeries.coeff_rescale]
  have hv := step_le_ker (N := fun _ ↦ K) (jetFiltration_antitone (0 : K) b)
    (jetCoeff 0 b) (jetCoeff_eq_zero_iff 0 b)
  exact limQuotientsCoefficients_map (τ := RingHom.id K) (N := fun _ ↦ K) (Q := fun _ ↦ K)
    (jetFiltration_antitone (0 : K) b) (jetCoeff (0 : K) b) hv
    (jetFiltration_antitone (0 : K) b) (jetCoeff (0 : K) b) hv (rescaleOrderGE q b)
    (fun n ↦ ⟨n, jetFiltration_le_comap_rescaleOrderGE q b n⟩) (i := i) (j := i) g h x

@[simp]
theorem jetLaurentSeries_rescaleJets (x : (jetTower (0 : K) b).lim) :
    jetLaurentSeries 0 b (rescaleJets q b x) =
      LaurentSeries.rescale q (jetLaurentSeries 0 b x) := by
  ext k
  rw [LaurentSeries.coeff_rescale, coeff_jetLaurentSeries, coeff_jetLaurentSeries]
  split
  · rw [mul_zero]
  · rw [jetTowerEquiv_rescaleJets, show b + ((k - b).toNat : ℤ) = k by omega]

variable {b} {c : ℤ} {n : ℕ}

/-- Rescaling a representative computes the rescaled jet at the same precision. -/
theorem limπ_rescaleJets_of_rep {x : (jetTower (0 : K) b).lim} {y : orderGE (0 : K) b}
    (hy : quotientsπ _ (jetFiltration_antitone (0 : K) b) n y = (jetTower (0 : K) b).limπ n x) :
    (jetTower (0 : K) b).limπ n (rescaleJets q b x) =
      quotientsπ _ (jetFiltration_antitone (0 : K) b) n (rescaleOrderGE q b y) := by
  rw [rescaleJets]
  exact limπ_limQuotientsMap (jetFiltration_antitone (0 : K) b)
    (jetFiltration_antitone (0 : K) b) (rescaleOrderGE q b) _
    (jetFiltration_le_comap_rescaleOrderGE q b n) hy

/-- Two length-`n` jets compute the product through length `n` at the sum of the bounds. -/
theorem coeff_jetLaurentSeries_mul_of_rep {x : (jetTower a b).lim} {y : (jetTower a c).lim}
    {s : orderGE a b} {t : orderGE a c}
    (hs : quotientsπ _ (jetFiltration_antitone a b) n s = (jetTower a b).limπ n x)
    (ht : quotientsπ _ (jetFiltration_antitone a c) n t = (jetTower a c).limπ n y)
    {k : ℤ} (hk : k < b + c + n) :
    (jetLaurentSeries a b x * jetLaurentSeries a c y).coeff k =
      (laurentSeries a (s.val * t.val)).coeff k := by
  rw [LaurentSeries.coeff_mul_eq_sum (le_orderTop_jetLaurentSeries x)
    (le_orderTop_jetLaurentSeries y),
    coeff_laurentSeries_mul_eq_sum ((mem_orderGE _ b).mp s.property)
      ((mem_orderGE _ c).mp t.property)]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hi
  rw [coeff_jetLaurentSeries_of_rep hs (by omega : i < b + n),
    coeff_jetLaurentSeries_of_rep ht (by omega : k - i < c + n)]

variable {ι κ δ : Type*}

/-- Matrix multiplication of completed germs can be computed on any finite representatives. -/
theorem coeff_jetLaurentSeries_matrix_mul_of_rep [Fintype κ]
    {X : Matrix ι κ (jetTower a b).lim} {Y : Matrix κ δ (jetTower a c).lim}
    {S : Matrix ι κ (orderGE a b)} {T : Matrix κ δ (orderGE a c)}
    (hs : ∀ i j, quotientsπ _ (jetFiltration_antitone a b) n (S i j) =
      (jetTower a b).limπ n (X i j))
    (ht : ∀ i j, quotientsπ _ (jetFiltration_antitone a c) n (T i j) =
      (jetTower a c).limπ n (Y i j))
    {k : ℤ} (hk : k < b + c + n) (i : ι) (j : δ) :
    ((X.map (jetLaurentSeries a b) * Y.map (jetLaurentSeries a c)) i j).coeff k =
      (laurentSeries a ((S.map Subtype.val * T.map Subtype.val) i j)).coeff k := by
  rw [Matrix.mul_apply, Matrix.mul_apply, map_sum, coeff_sum, coeff_sum]
  exact Finset.sum_congr rfl fun r _ ↦ coeff_jetLaurentSeries_mul_of_rep (hs i r) (ht r j) hk

/-- An entrywise representative of a matrix at precision `n`. -/
abbrev RepresentsJet (n : ℕ) (S : Matrix ι κ (orderGE a b)) (X : Matrix ι κ (jetTower a b).lim) :
    Prop := ∀ i j, quotientsπ _ (jetFiltration_antitone a b) n (S i j) =
      (jetTower a b).limπ n (X i j)

theorem exists_representsJet (n : ℕ) (X : Matrix ι κ (jetTower a b).lim) :
    ∃ S, RepresentsJet n S X := by
  choose s hs using fun i j ↦ quotientsπ_surjective _ (jetFiltration_antitone a b) n
    ((jetTower a b).limπ n (X i j))
  exact ⟨Matrix.of s, hs⟩

theorem RepresentsJet.rescale {S : Matrix ι κ (orderGE (0 : K) b)}
    {X : Matrix ι κ (jetTower (0 : K) b).lim} (hs : RepresentsJet n S X) :
    RepresentsJet n (S.map (rescaleOrderGE q b)) (X.map (rescaleJets q b)) :=
  fun i j ↦ (limπ_rescaleJets_of_rep q (hs i j)).symm

variable [Fintype ι] [Fintype κ]

/-- The formal horizontal equation holds exactly when it holds to every precision
on the meromorphic representatives. A common order bound `b` is used for the two systems
and an independent bound `c` for the rectangular horizontal map. -/
theorem horizontal_iff_forall_jets
    (A : Matrix ι ι (jetTower (0 : K) b).lim) (B : Matrix κ κ (jetTower (0 : K) b).lim)
    (G : Matrix ι κ (jetTower (0 : K) c).lim) :
    A.map (jetLaurentSeries 0 b) * G.map (jetLaurentSeries 0 c) =
      (G.map (jetLaurentSeries 0 c)).map (LaurentSeries.rescale q) *
        B.map (jetLaurentSeries 0 b) ↔
      ∀ (n : ℕ) S T H, RepresentsJet n S A → RepresentsJet n T B → RepresentsJet n H G →
        ∀ i j, (S.map Subtype.val * H.map Subtype.val -
          (H.map Subtype.val).map (rescale q) * T.map Subtype.val) i j ∈
            orderGE (0 : K) (b + c + n) := by
  have he : (G.map (jetLaurentSeries (0 : K) c)).map (LaurentSeries.rescale q) =
      (G.map (rescaleJets q c)).map (jetLaurentSeries 0 c) :=
    Matrix.ext fun i j ↦ (jetLaurentSeries_rescaleJets q c (G i j)).symm
  rw [he]
  have h (n : ℕ) (S T H) (hs : RepresentsJet n S A) (ht : RepresentsJet n T B)
      (hh : RepresentsJet n H G) (i : ι) (j : κ) (k : ℤ) (hk : k < b + c + n) :
      ((A.map (jetLaurentSeries (0 : K) b) * G.map (jetLaurentSeries 0 c)) i j).coeff k =
        (((G.map (rescaleJets q c)).map (jetLaurentSeries 0 c) *
          B.map (jetLaurentSeries 0 b)) i j).coeff k ↔
        (laurentSeries 0 ((S.map Subtype.val * H.map Subtype.val -
          (H.map Subtype.val).map (rescale q) * T.map Subtype.val) i j)).coeff k = 0 := by
    rw [coeff_jetLaurentSeries_matrix_mul_of_rep hs hh hk,
      coeff_jetLaurentSeries_matrix_mul_of_rep (hh.rescale q) ht (by omega : k < c + b + n),
      Matrix.sub_apply, map_sub, coeff_sub, sub_eq_zero]
    rfl
  constructor
  · intro eq n S T H hs ht hh i j
    rw [mem_orderGE, ← orderTop_laurentSeries, le_orderTop_iff_forall]
    intro k hk
    exact (h n S T H hs ht hh i j k (WithTop.coe_lt_coe.mp hk)).mp (by rw [eq])
  · intro eq
    ext i j k
    let n := (k - (b + c) + 1).toNat
    obtain ⟨S, hs⟩ := exists_representsJet n A
    obtain ⟨T, ht⟩ := exists_representsJet n B
    obtain ⟨H, hh⟩ := exists_representsJet n G
    have hm := eq n S T H hs ht hh i j
    rw [mem_orderGE, ← orderTop_laurentSeries, le_orderTop_iff_forall] at hm
    exact (h n S T H hs ht hh i j k (by omega)).mpr (hm k (WithTop.coe_lt_coe.mpr (by omega)))

omit [Fintype ι] in
/-- A formal inverse identity can be checked on the finite analytic windows.
The two matrices may have different pole bounds. -/
theorem mul_eq_one_iff_forall_jets [DecidableEq ι]
    (G : Matrix ι κ (jetTower a b).lim) (H : Matrix κ ι (jetTower a c).lim) :
    G.map (jetLaurentSeries a b) * H.map (jetLaurentSeries a c) = 1 ↔
      ∀ (n : ℕ) S T, RepresentsJet n S G → RepresentsJet n T H →
        ∀ i j, (S.map Subtype.val * T.map Subtype.val -
          (1 : Matrix ι ι (meromorphicGerms K a))) i j ∈ orderGE a (b + c + n) := by
  have h (n : ℕ) (S T) (hs : RepresentsJet n S G) (ht : RepresentsJet n T H)
      (i j : ι) (k : ℤ) (hk : k < b + c + n) :
      ((G.map (jetLaurentSeries a b) * H.map (jetLaurentSeries a c)) i j).coeff k =
        ((1 : Matrix ι ι K⸨X⸩) i j).coeff k ↔
        (laurentSeries a ((S.map Subtype.val * T.map Subtype.val -
          (1 : Matrix ι ι (meromorphicGerms K a))) i j)).coeff k = 0 := by
    rw [coeff_jetLaurentSeries_matrix_mul_of_rep hs ht hk, Matrix.sub_apply,
      map_sub, coeff_sub, sub_eq_zero, Matrix.one_apply, Matrix.one_apply]
    split <;> simp
  constructor
  · intro eq n S T hs ht i j
    rw [mem_orderGE, ← orderTop_laurentSeries, le_orderTop_iff_forall]
    exact fun k hk ↦ (h n S T hs ht i j k (WithTop.coe_lt_coe.mp hk)).mp (by rw [eq])
  · intro eq
    ext i j k
    let n := (k - (b + c) + 1).toNat
    obtain ⟨S, hs⟩ := exists_representsJet n G
    obtain ⟨T, ht⟩ := exists_representsJet n H
    have hm := eq n S T hs ht i j
    rw [mem_orderGE, ← orderTop_laurentSeries, le_orderTop_iff_forall] at hm
    exact (h n S T hs ht i j k (by omega)).mpr (hm k (WithTop.coe_lt_coe.mpr (by omega)))

/-- Invertibility after formal localization is equivalent to the existence of compatible
inverse jets with a single order bound independent of precision. -/
theorem isUnit_iff_exists_inverse_jets [DecidableEq ι] (G : Matrix ι ι (jetTower a b).lim) :
    IsUnit (G.map (jetLaurentSeries a b)) ↔
      ∃ (d : ℤ) (H : Matrix ι ι (jetTower a d).lim), ∀ (n : ℕ) S T,
        RepresentsJet n S G → RepresentsJet n T H →
          ∀ i j, (S.map Subtype.val * T.map Subtype.val - 1) i j ∈ orderGE a (b + d + n) := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨Y, hY⟩
    obtain ⟨d, x, hx⟩ := exists_forall_jetLaurentSeries_eq a (fun p : ι × ι ↦ Y p.1 p.2)
    let H := Matrix.of (fun i j ↦ x (i, j))
    have he : H.map (jetLaurentSeries a d) = Y := Matrix.ext fun i j ↦ hx (i, j)
    exact ⟨d, H, (mul_eq_one_iff_forall_jets G H).mp (by rw [he, hY])⟩
  · rintro ⟨d, H, hH⟩
    exact ⟨_, (mul_eq_one_iff_forall_jets G H).mpr hH⟩

end TauCeti.meromorphicGerms
