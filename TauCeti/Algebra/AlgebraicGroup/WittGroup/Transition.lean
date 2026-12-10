/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.WittGroup.Frobenius
public import TauCeti.RingTheory.WittVector.Truncated.Verschiebung

/-!
# Truncation, Verschiebung, inclusion and Frobenius between the Witt groups

Fix a prime `p`. The Witt vector groups `W_n` of the various lengths `n`
(`TauCeti.WittGroup.coordinateHopfAlgebra`) are related by two homomorphisms of group schemes,
defined over every commutative ring `R`:

* the *truncation* `r : W_m → W_n` for `n ≤ m`, forgetting the Witt coordinates of index at least
  `n`; contravariantly it sends each coordinate `X_i` of `W_n` to the coordinate `X_i` of `W_m`;
* the *Verschiebung* `v : W_n → W_{n+1}`, `(a_0, …, a_{n-1}) ↦ (0, a_0, …, a_{n-1})`;
  contravariantly it sends `X_0` to `0` and `X_{i+1}` to `X_i`; more generally its iterate
  `v^k : W_n → W_{n+k}` inserts `k` zero coordinates, and contravariantly sends `X_j` to `0` for
  `j < k` and `X_{i+k}` to `X_i`.

Both are homomorphisms because truncation and Verschiebung of truncated Witt vectors are additive,
and they commute: `r ∘ v = v ∘ r` as maps `W_m → W_{n+1}`; for `m = n + 1` both sides are the
Verschiebung endomorphism of `W_{n+1}`. The composite `r ∘ v^k : W_n → W_{n+k} → W_k` is
trivial.
Over a base of characteristic `p` they also commute with the iterated Frobenius `F^k`
(`TauCeti.WittGroup.iterateFrobenius`), which acts on every coordinate by the `p^k`-th power, so
they restrict to the finite Witt groups `W_n^m = ker(F^m : W_n → W_n)`
(`TauCeti.WittGroup.frobeniusKernelHopfAlgebra`). Between these there are two further maps:

* the *inclusion* `i : W_n^m ↪ W_n^{m'}` for `m ≤ m'`;
* the *Frobenius* `f : W_n^{m+k} → W_n^m` induced by `F^k`, which maps `W_n^{m+k}` into `W_n^m`.

They satisfy `i ∘ f = F^k` on `W_n^{m+k}` and `f ∘ i = F^k` on `W_n^m`, and `r` and `v` commute
with one another and with each of `i` and `f`. In particular the `W_n^m` form a direct system
under `v` and `i`: the contravariant Dieudonné module of a local–local finite commutative group
scheme `G` over a perfect field is the colimit of the groups `Hom(G, W_n^m)` along this system.

All maps are stated contravariantly, as morphisms of coordinate Hopf algebras, and each map of
finite Witt groups is characterized by its compatibility with the inclusions `W_n^m ↪ W_n`, that
is, with the quotient maps of coordinate Hopf algebras.

## Main declarations

* `TauCeti.WittGroup.truncation`, `TauCeti.WittGroup.verschiebung`: the maps `r` and `v` between
  Witt groups; on points they are `TruncatedWittVector.truncate` and
  `TruncatedWittVector.verschiebung`
  (`TauCeti.WittGroup.toAdd_pointsMulEquiv_mapDomain_truncation`,
  `TauCeti.WittGroup.toAdd_pointsMulEquiv_mapDomain_verschiebung`).
* `TauCeti.WittGroup.iterateVerschiebung`: the iterated Verschiebung `v^k`, which on points is
  `TruncatedWittVector.iterateVerschiebung`
  (`TauCeti.WittGroup.toAdd_pointsMulEquiv_mapDomain_iterateVerschiebung`).
* `TauCeti.WittGroup.truncation_comp_verschiebung`: `r ∘ v = v ∘ r`.
* `TauCeti.WittGroup.truncation_comp_iterateVerschiebung`: `r ∘ v^k : W_n → W_k` is trivial.
* `TauCeti.WittGroup.frobeniusKernelTruncation`, `TauCeti.WittGroup.frobeniusKernelVerschiebung`,
  `TauCeti.WittGroup.frobeniusKernelInclusion`,
  `TauCeti.WittGroup.frobeniusKernelIterateFrobenius`,
  `TauCeti.WittGroup.frobeniusKernelIterateVerschiebung`: the maps `r`, `v`, `i`, `f` and `v^k`
  between finite Witt groups, with their action on the classes of functions on `W_n`
  (`TauCeti.WittGroup.frobeniusKernelTruncation_hom_mk` and its siblings).
* `TauCeti.WittGroup.mkQuotient_comp_frobeniusKernelInclusion_comp_frobeniusKernelIterateFrobenius`
  and
  `TauCeti.WittGroup.mkQuotient_comp_frobeniusKernelIterateFrobenius_comp_frobeniusKernelInclusion`:
  `i ∘ f = F^k` and `f ∘ i = F^k`.

## References

* R. Pink, *Finite group schemes*, lecture course WS 2004/05, ETH Zürich lecture notes, §22,
  <https://people.math.ethz.ch/~pink/ftp/FGS/CompleteNotes.pdf>.
* M. Demazure, *Lectures on p-divisible groups*, Lecture Notes in Mathematics 302, Springer,
  1972, Chapter III, §1.
-/

public section

noncomputable section

open CategoryTheory MvPolynomial WithConv
open scoped TensorProduct

namespace TauCeti

namespace WittGroup

universe u v

variable (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]

section Truncation

variable {n m : ℕ}

/-- The coordinate algebra map `X_i ↦ X_i` from `W_n` to `W_m`, for `n ≤ m`. It underlies the
truncation `TauCeti.WittGroup.truncation`. -/
private def truncationAlgHom (h : n ≤ m) :
    coordinateHopfAlgebra p n R →ₐ[R] coordinateHopfAlgebra p m R :=
  (aeval fun i ↦ coordinateAlgEquiv p m R (X (Fin.castLE h i))).comp
    (coordinateAlgEquiv p n R).symm.toAlgHom

private theorem truncationAlgHom_X (h : n ≤ m) (i : Fin n) :
    truncationAlgHom p R h (coordinateAlgEquiv p n R (X i)) =
      coordinateAlgEquiv p m R (X (Fin.castLE h i)) := by
  simp [truncationAlgHom]

private theorem counitAlgHom_comp_truncationAlgHom (h : n ≤ m) :
    (Bialgebra.counitAlgHom R (coordinateHopfAlgebra p m R)).comp (truncationAlgHom p R h) =
      Bialgebra.counitAlgHom R (coordinateHopfAlgebra p n R) := by
  refine coordinateHopfAlgebra_algHom_ext p n R fun i ↦ ?_
  simp [truncationAlgHom_X]

/-- The coordinate map `X_i ↦ X_i` is compatible with the comultiplications: truncating a sum of
Witt vectors is the sum of the truncations. -/
private theorem map_comp_comul_truncationAlgHom (h : n ≤ m) :
    (Algebra.TensorProduct.map (truncationAlgHom p R h) (truncationAlgHom p R h)).comp
        (Bialgebra.comulAlgHom R (coordinateHopfAlgebra p n R)) =
      (Bialgebra.comulAlgHom R (coordinateHopfAlgebra p m R)).comp
        (truncationAlgHom p R h) :=
  map_comp_comulAlgHom_of_coeff_add p n R _ fun i ↦ by
    simp only [truncationAlgHom_X, Bialgebra.comulAlgHom_apply, coordinateHopfAlgebra_comul_X]
    rw [← TruncatedWittVector.coeff_truncate h, map_add]
    congr 2 <;> ext j <;> simp

/-- **The truncation `r : W_m → W_n`** of Witt vector groups, for `n ≤ m`, as a morphism of
coordinate Hopf algebras from `W_n` to `W_m`: it sends each coordinate `X_i` of `W_n` to the
coordinate `X_i` of `W_m`. On `A`-points it forgets the Witt coordinates of index at least `n`
(`TauCeti.WittGroup.toAdd_pointsMulEquiv_mapDomain_truncation`). -/
def truncation (h : n ≤ m) : coordinateHopfAlgebra p n R ⟶ coordinateHopfAlgebra p m R :=
  _root_.CommHopfAlgCat.ofHom <| BialgHom.ofAlgHom (truncationAlgHom p R h)
    (counitAlgHom_comp_truncationAlgHom p R h) (map_comp_comul_truncationAlgHom p R h)

/-- The truncation sends the coordinate `X_i` of `W_n` to the coordinate `X_i` of `W_m`. -/
@[simp]
theorem truncation_hom_X (h : n ≤ m) (i : Fin n) :
    (truncation p R h).hom (coordinateAlgEquiv p n R (X i)) =
      coordinateAlgEquiv p m R (X (Fin.castLE h i)) :=
  truncationAlgHom_X p R h i

/-- Truncating to the same length is the identity. -/
@[simp]
theorem truncation_refl : truncation p R (le_refl n) = 𝟙 _ :=
  coordinateHopfAlgebra_hom_ext p n R fun i ↦ by simp

/-- Truncations compose: truncating from `W_k` to `W_m` and then to `W_n` is truncating from
`W_k` to `W_n`. -/
@[reassoc (attr := simp)]
theorem truncation_comp_truncation {k : ℕ} (h : n ≤ m) (h' : m ≤ k) :
    truncation p R h ≫ truncation p R h' = truncation p R (h.trans h') :=
  coordinateHopfAlgebra_hom_ext p n R fun i ↦ by simp

/-- On coordinate polynomials, the truncation renames the coordinates along `Fin.castLE h`. -/
private theorem truncation_hom_comp_coordinateAlgEquiv (h : n ≤ m) :
    ((truncation p R h).hom : coordinateHopfAlgebra p n R →ₐ[R] coordinateHopfAlgebra p m R).comp
        (coordinateAlgEquiv p n R).toAlgHom =
      (coordinateAlgEquiv p m R).toAlgHom.comp (rename (Fin.castLE h)) :=
  algHom_ext fun i ↦ by simp

private theorem truncation_hom_coordinateAlgEquiv (h : n ≤ m) (q : MvPolynomial (Fin n) R) :
    (truncation p R h).hom (coordinateAlgEquiv p n R q) =
      coordinateAlgEquiv p m R (rename (Fin.castLE h) q) :=
  AlgHom.congr_fun (truncation_hom_comp_coordinateAlgEquiv p R h) q

/-- The coordinate map of the truncation `r : W_m → W_n` is injective: it renames the
coordinates along the injection `Fin.castLE h`, so the truncation is an epimorphism. -/
theorem truncation_injective (h : n ≤ m) : Function.Injective (truncation p R h).hom := by
  intro a b hab
  obtain ⟨q, rfl⟩ := (coordinateAlgEquiv p n R).surjective a
  obtain ⟨q', rfl⟩ := (coordinateAlgEquiv p n R).surjective b
  rw [truncation_hom_coordinateAlgEquiv, truncation_hom_coordinateAlgEquiv] at hab
  exact congrArg _ <| rename_injective _ (Fin.castLE_injective h)
    ((coordinateAlgEquiv p m R).injective hab)

/-- **The truncation on points.** On an `A`-point of `W_m`, the truncation `r : W_m → W_n` is the
truncation of truncated Witt vectors.

This is not a `simp` lemma: the `@[simp]` lemma `BialgHom.mapDomain_apply` already rewrites its
left-hand side. -/
theorem toAdd_pointsMulEquiv_mapDomain_truncation {A : Type v} [CommRing A] [Algebra R A]
    (h : n ≤ m) (F : WithConv (coordinateHopfAlgebra p m R →ₐ[R] A)) :
    (pointsMulEquiv (BialgHom.mapDomain (truncation p R h).hom F)).toAdd =
      TruncatedWittVector.truncate h (pointsMulEquiv F).toAdd := by
  ext i
  simp

end Truncation

section Verschiebung

variable (n : ℕ)

/-- The coordinate algebra map from `W_{n+1}` to `W_n` sending `X_0` to `0` and `X_{i+1}` to
`X_i`. It underlies the Verschiebung `TauCeti.WittGroup.verschiebung`. -/
private def verschiebungAlgHom :
    coordinateHopfAlgebra p (n + 1) R →ₐ[R] coordinateHopfAlgebra p n R :=
  (aeval (Fin.cases 0 fun i ↦ coordinateAlgEquiv p n R (X i))).comp
    (coordinateAlgEquiv p (n + 1) R).symm.toAlgHom

private theorem verschiebungAlgHom_X_zero :
    verschiebungAlgHom p R n (coordinateAlgEquiv p (n + 1) R (X 0)) = 0 := by
  simp [verschiebungAlgHom]

private theorem verschiebungAlgHom_X_succ (i : Fin n) :
    verschiebungAlgHom p R n (coordinateAlgEquiv p (n + 1) R (X i.succ)) =
      coordinateAlgEquiv p n R (X i) := by
  simp [verschiebungAlgHom]

private theorem counitAlgHom_comp_verschiebungAlgHom :
    (Bialgebra.counitAlgHom R (coordinateHopfAlgebra p n R)).comp (verschiebungAlgHom p R n) =
      Bialgebra.counitAlgHom R (coordinateHopfAlgebra p (n + 1) R) := by
  refine coordinateHopfAlgebra_algHom_ext p (n + 1) R fun i ↦ ?_
  cases i using Fin.cases <;> simp [verschiebungAlgHom_X_zero, verschiebungAlgHom_X_succ]

/-- The coordinate map of the Verschiebung is compatible with the comultiplications: the
Verschiebung of truncated Witt vectors is additive. -/
private theorem map_comp_comul_verschiebungAlgHom :
    (Algebra.TensorProduct.map (verschiebungAlgHom p R n) (verschiebungAlgHom p R n)).comp
        (Bialgebra.comulAlgHom R (coordinateHopfAlgebra p (n + 1) R)) =
      (Bialgebra.comulAlgHom R (coordinateHopfAlgebra p n R)).comp
        (verschiebungAlgHom p R n) :=
  map_comp_comulAlgHom_of_coeff_add p (n + 1) R _ fun j ↦ by
    -- The images of the coordinates of `W_{n+1}` are the Verschiebung of the coordinates of
    -- `W_n`, so the sum of the two Witt vectors they form is the Verschiebung of the sum of the
    -- two generic Witt vectors of the tensor square of `W_n`.
    have key :
        TruncatedWittVector.mk p
            (fun j ↦ verschiebungAlgHom p R n (coordinateAlgEquiv p (n + 1) R (X j)) ⊗ₜ[R] 1) +
          TruncatedWittVector.mk p
            (fun j ↦ 1 ⊗ₜ[R] verschiebungAlgHom p R n (coordinateAlgEquiv p (n + 1) R (X j))) =
        TruncatedWittVector.verschiebung n
          (TruncatedWittVector.mk p (fun j ↦ coordinateAlgEquiv p n R (X j) ⊗ₜ[R] 1) +
            TruncatedWittVector.mk p (fun j ↦ 1 ⊗ₜ[R] coordinateAlgEquiv p n R (X j))) := by
      rw [map_add]
      congr 1 <;> ext k <;> cases k using Fin.cases <;>
        simp [TruncatedWittVector.coeff_mk, verschiebungAlgHom_X_zero, verschiebungAlgHom_X_succ]
    rw [key]
    cases j using Fin.cases
    · simp [verschiebungAlgHom_X_zero]
    · rw [TruncatedWittVector.verschiebung_coeff_succ, verschiebungAlgHom_X_succ,
        Bialgebra.comulAlgHom_apply, coordinateHopfAlgebra_comul_X]

/-- **The Verschiebung `v : W_n → W_{n+1}`** of Witt vector groups, as a morphism of coordinate
Hopf algebras from `W_{n+1}` to `W_n`: it sends the coordinate `X_0` to `0` and `X_{i+1}` to
`X_i`. On `A`-points it is the Verschiebung `(a_0, …, a_{n-1}) ↦ (0, a_0, …, a_{n-1})` of
truncated Witt vectors (`TauCeti.WittGroup.toAdd_pointsMulEquiv_mapDomain_verschiebung`). -/
def verschiebung : coordinateHopfAlgebra p (n + 1) R ⟶ coordinateHopfAlgebra p n R :=
  _root_.CommHopfAlgCat.ofHom <| BialgHom.ofAlgHom (verschiebungAlgHom p R n)
    (counitAlgHom_comp_verschiebungAlgHom p R n) (map_comp_comul_verschiebungAlgHom p R n)

/-- The Verschiebung kills the coordinate `X_0` of `W_{n+1}`. -/
@[simp]
theorem verschiebung_hom_X_zero :
    (verschiebung p R n).hom (coordinateAlgEquiv p (n + 1) R (X 0)) = 0 :=
  verschiebungAlgHom_X_zero p R n

/-- The Verschiebung sends the coordinate `X_{i+1}` of `W_{n+1}` to the coordinate `X_i` of
`W_n`. -/
@[simp]
theorem verschiebung_hom_X_succ (i : Fin n) :
    (verschiebung p R n).hom (coordinateAlgEquiv p (n + 1) R (X i.succ)) =
      coordinateAlgEquiv p n R (X i) :=
  verschiebungAlgHom_X_succ p R n i

/-- On coordinate polynomials renamed along `Fin.succ`, the Verschiebung undoes the renaming. -/
private theorem verschiebung_hom_comp_coordinateAlgEquiv_comp_rename :
    ((verschiebung p R n).hom :
        coordinateHopfAlgebra p (n + 1) R →ₐ[R] coordinateHopfAlgebra p n R).comp
        ((coordinateAlgEquiv p (n + 1) R).toAlgHom.comp (rename Fin.succ)) =
      (coordinateAlgEquiv p n R).toAlgHom :=
  algHom_ext fun i ↦ by simp

/-- The coordinate map of the Verschiebung `v : W_n → W_{n+1}` is surjective, since each
coordinate `X_i` of `W_n` is the image of `X_{i+1}`: the Verschiebung is a closed immersion. -/
theorem verschiebung_surjective : Function.Surjective (verschiebung p R n).hom := by
  intro y
  obtain ⟨q, rfl⟩ := (coordinateAlgEquiv p n R).surjective y
  exact ⟨coordinateAlgEquiv p (n + 1) R (rename Fin.succ q),
    AlgHom.congr_fun (verschiebung_hom_comp_coordinateAlgEquiv_comp_rename p R n) q⟩

/-- **The Verschiebung on points.** On an `A`-point of `W_n`, the Verschiebung
`v : W_n → W_{n+1}` is the Verschiebung of truncated Witt vectors.

This is not a `simp` lemma: the `@[simp]` lemma `BialgHom.mapDomain_apply` already rewrites its
left-hand side. -/
theorem toAdd_pointsMulEquiv_mapDomain_verschiebung {A : Type v} [CommRing A] [Algebra R A]
    (F : WithConv (coordinateHopfAlgebra p n R →ₐ[R] A)) :
    (pointsMulEquiv (BialgHom.mapDomain (verschiebung p R n).hom F)).toAdd =
      TruncatedWittVector.verschiebung n (pointsMulEquiv F).toAdd := by
  ext j
  cases j using Fin.cases <;> simp

/-- **Truncation commutes with Verschiebung**: `r ∘ v = v ∘ r` as maps `W_{m} → W_{n+1}`, for
`n ≤ m`. For `m = n + 1` both sides are the Verschiebung endomorphism
`(a_0, …, a_n) ↦ (0, a_0, …, a_{n-1})` of `W_{n+1}`. -/
@[reassoc]
theorem truncation_comp_verschiebung {m : ℕ} (h : n ≤ m) :
    truncation p R (Nat.succ_le_succ h) ≫ verschiebung p R m =
      verschiebung p R n ≫ truncation p R h :=
  coordinateHopfAlgebra_hom_ext p (n + 1) R fun j ↦ by
    cases j using Fin.cases <;> simp

end Verschiebung

section IterateVerschiebung

variable (n k : ℕ)

/-- A property of the coordinates of `W_{n+k}` holds for all of them once it holds for the first
`k` and for the shifted coordinates `i + k`, `i < n`. -/
private theorem fin_add_cases {P : Fin (n + k) → Prop} (hlt : ∀ j : Fin (n + k), (j : ℕ) < k → P j)
    (haddNat : ∀ i : Fin n, P (i.addNat k)) (j : Fin (n + k)) : P j := by
  by_cases hj : (j : ℕ) < k
  · exact hlt j hj
  · simpa only [Fin.addNat_subNat] using haddNat (j.subNat k (not_lt.mp hj))

/-- The coordinate algebra map from `W_{n+k}` to `W_n` sending `X_j` to `0` for `j < k` and
`X_{i+k}` to `X_i`. It underlies the iterated Verschiebung
`TauCeti.WittGroup.iterateVerschiebung`. -/
private def iterateVerschiebungAlgHom :
    coordinateHopfAlgebra p (n + k) R →ₐ[R] coordinateHopfAlgebra p n R :=
  (aeval fun j : Fin (n + k) ↦
      if h : (j : ℕ) < k then 0 else coordinateAlgEquiv p n R (X (j.subNat k (not_lt.mp h)))).comp
    (coordinateAlgEquiv p (n + k) R).symm.toAlgHom

private theorem iterateVerschiebungAlgHom_X_of_lt (j : Fin (n + k)) (hj : (j : ℕ) < k) :
    iterateVerschiebungAlgHom p R n k (coordinateAlgEquiv p (n + k) R (X j)) = 0 := by
  simp [iterateVerschiebungAlgHom, hj]

private theorem iterateVerschiebungAlgHom_X_addNat (i : Fin n) :
    iterateVerschiebungAlgHom p R n k (coordinateAlgEquiv p (n + k) R (X (i.addNat k))) =
      coordinateAlgEquiv p n R (X i) := by
  simp [iterateVerschiebungAlgHom]

private theorem counitAlgHom_comp_iterateVerschiebungAlgHom :
    (Bialgebra.counitAlgHom R (coordinateHopfAlgebra p n R)).comp
        (iterateVerschiebungAlgHom p R n k) =
      Bialgebra.counitAlgHom R (coordinateHopfAlgebra p (n + k) R) :=
  coordinateHopfAlgebra_algHom_ext p (n + k) R <| fin_add_cases n k
    (fun j hj ↦ by simp [iterateVerschiebungAlgHom_X_of_lt p R n k j hj])
    (fun i ↦ by simp [iterateVerschiebungAlgHom_X_addNat])

/-- The coordinate map of the iterated Verschiebung is compatible with the comultiplications:
the iterated Verschiebung of truncated Witt vectors is additive. -/
private theorem map_comp_comul_iterateVerschiebungAlgHom :
    (Algebra.TensorProduct.map (iterateVerschiebungAlgHom p R n k)
        (iterateVerschiebungAlgHom p R n k)).comp
        (Bialgebra.comulAlgHom R (coordinateHopfAlgebra p (n + k) R)) =
      (Bialgebra.comulAlgHom R (coordinateHopfAlgebra p n R)).comp
        (iterateVerschiebungAlgHom p R n k) :=
  map_comp_comulAlgHom_of_coeff_add p (n + k) R _ fun j ↦ by
    -- The images of the coordinates of `W_{n+k}` are the iterated Verschiebung of the
    -- coordinates of `W_n`, so the sum of the two Witt vectors they form is the iterated
    -- Verschiebung of the sum of the two generic Witt vectors of the tensor square of `W_n`.
    have key :
        TruncatedWittVector.mk p (fun j ↦
            iterateVerschiebungAlgHom p R n k (coordinateAlgEquiv p (n + k) R (X j)) ⊗ₜ[R] 1) +
          TruncatedWittVector.mk p (fun j ↦
            1 ⊗ₜ[R] iterateVerschiebungAlgHom p R n k (coordinateAlgEquiv p (n + k) R (X j))) =
        TruncatedWittVector.iterateVerschiebung n k
          (TruncatedWittVector.mk p (fun j ↦ coordinateAlgEquiv p n R (X j) ⊗ₜ[R] 1) +
            TruncatedWittVector.mk p (fun j ↦ 1 ⊗ₜ[R] coordinateAlgEquiv p n R (X j))) := by
      rw [map_add]
      congr 1 <;> ext j <;> induction j using fin_add_cases n k with
        | hlt j hj =>
          simp [TruncatedWittVector.coeff_mk, iterateVerschiebungAlgHom_X_of_lt p R n k j hj,
            TruncatedWittVector.iterateVerschiebung_coeff_of_lt _ _ _ _ hj]
        | haddNat i => simp [TruncatedWittVector.coeff_mk, iterateVerschiebungAlgHom_X_addNat]
    rw [key]
    induction j using fin_add_cases n k with
    | hlt j hj =>
      rw [TruncatedWittVector.iterateVerschiebung_coeff_of_lt _ _ _ _ hj,
        iterateVerschiebungAlgHom_X_of_lt p R n k j hj, map_zero]
    | haddNat i =>
      rw [TruncatedWittVector.iterateVerschiebung_coeff_addNat, iterateVerschiebungAlgHom_X_addNat,
        Bialgebra.comulAlgHom_apply, coordinateHopfAlgebra_comul_X]

/-- **The iterated Verschiebung `v^k : W_n → W_{n+k}`** of Witt vector groups, as a morphism of
coordinate Hopf algebras from `W_{n+k}` to `W_n`: it sends the coordinates `X_j` with `j < k` to
`0` and `X_{i+k}` to `X_i`. On `A`-points it inserts `k` zero Witt coordinates,
`(a_0, …, a_{n-1}) ↦ (0, …, 0, a_0, …, a_{n-1})`
(`TauCeti.WittGroup.toAdd_pointsMulEquiv_mapDomain_iterateVerschiebung`). -/
def iterateVerschiebung : coordinateHopfAlgebra p (n + k) R ⟶ coordinateHopfAlgebra p n R :=
  _root_.CommHopfAlgCat.ofHom <| BialgHom.ofAlgHom (iterateVerschiebungAlgHom p R n k)
    (counitAlgHom_comp_iterateVerschiebungAlgHom p R n k)
    (map_comp_comul_iterateVerschiebungAlgHom p R n k)

/-- The iterated Verschiebung `v^k` kills the coordinates `X_j` of `W_{n+k}` with `j < k`. -/
theorem iterateVerschiebung_hom_X_of_lt (j : Fin (n + k)) (hj : (j : ℕ) < k) :
    (iterateVerschiebung p R n k).hom (coordinateAlgEquiv p (n + k) R (X j)) = 0 :=
  iterateVerschiebungAlgHom_X_of_lt p R n k j hj

/-- The iterated Verschiebung `v^k` sends the coordinate `X_{i+k}` of `W_{n+k}` to the coordinate
`X_i` of `W_n`. -/
@[simp]
theorem iterateVerschiebung_hom_X_addNat (i : Fin n) :
    (iterateVerschiebung p R n k).hom (coordinateAlgEquiv p (n + k) R (X (i.addNat k))) =
      coordinateAlgEquiv p n R (X i) :=
  iterateVerschiebungAlgHom_X_addNat p R n k i

/-- The single iterated Verschiebung is the Verschiebung. -/
@[simp]
theorem iterateVerschiebung_one : iterateVerschiebung p R n 1 = verschiebung p R n :=
  coordinateHopfAlgebra_hom_ext p (n + 1) R fun j ↦ by
    cases j using Fin.cases with
    | zero => simpa using iterateVerschiebung_hom_X_of_lt p R n 1 0 (by simp)
    | succ i => simpa using iterateVerschiebung_hom_X_addNat p R n 1 i

/-- On coordinate polynomials renamed along `Fin.addNat`, the iterated Verschiebung undoes the
renaming. -/
private theorem iterateVerschiebung_hom_comp_coordinateAlgEquiv_comp_rename :
    ((iterateVerschiebung p R n k).hom :
        coordinateHopfAlgebra p (n + k) R →ₐ[R] coordinateHopfAlgebra p n R).comp
        ((coordinateAlgEquiv p (n + k) R).toAlgHom.comp (rename (Fin.addNat · k))) =
      (coordinateAlgEquiv p n R).toAlgHom :=
  algHom_ext fun i ↦ by simp

/-- The coordinate map of the iterated Verschiebung `v^k : W_n → W_{n+k}` is surjective: the
iterated Verschiebung is a closed immersion. -/
theorem iterateVerschiebung_surjective : Function.Surjective (iterateVerschiebung p R n k).hom := by
  intro y
  obtain ⟨q, rfl⟩ := (coordinateAlgEquiv p n R).surjective y
  exact ⟨coordinateAlgEquiv p (n + k) R (rename (Fin.addNat · k) q),
    AlgHom.congr_fun (iterateVerschiebung_hom_comp_coordinateAlgEquiv_comp_rename p R n k) q⟩

/-- **The iterated Verschiebung on points.** On an `A`-point of `W_n`, the iterated Verschiebung
`v^k : W_n → W_{n+k}` is the iterated Verschiebung of truncated Witt vectors.

This is not a `simp` lemma: the `@[simp]` lemma `BialgHom.mapDomain_apply` already rewrites its
left-hand side. -/
theorem toAdd_pointsMulEquiv_mapDomain_iterateVerschiebung {A : Type v} [CommRing A]
    [Algebra R A] (F : WithConv (coordinateHopfAlgebra p n R →ₐ[R] A)) :
    (pointsMulEquiv (BialgHom.mapDomain (iterateVerschiebung p R n k).hom F)).toAdd =
      TruncatedWittVector.iterateVerschiebung n k (pointsMulEquiv F).toAdd := by
  ext j
  induction j using fin_add_cases n k with
  | hlt j hj =>
    simp [iterateVerschiebung_hom_X_of_lt p R n k j hj,
      TruncatedWittVector.iterateVerschiebung_coeff_of_lt _ _ _ _ hj]
  | haddNat i => simp

/-- The composite `r ∘ v^k : W_n → W_{n+k} → W_k` of the iterated Verschiebung and the truncation
is the trivial homomorphism: `v^k` inserts `k` zero Witt coordinates, which `r` keeps. -/
theorem truncation_comp_iterateVerschiebung :
    truncation p R (Nat.le_add_left k n) ≫ iterateVerschiebung p R n k =
      _root_.CommHopfAlgCat.ofHom
        ((Bialgebra.unitBialgHom R _).comp (Bialgebra.counitBialgHom R _)) :=
  coordinateHopfAlgebra_hom_ext p k R fun j ↦ by
    simp [iterateVerschiebung_hom_X_of_lt p R n k _ (by simp : (Fin.castLE _ j : ℕ) < k)]

end IterateVerschiebung

section Frobenius

variable [CharP R p] {n : ℕ}

/-- The truncation commutes with the iterated Frobenius: `F^k ∘ r = r ∘ F^k`. -/
@[reassoc]
theorem iterateFrobenius_comp_truncation {m : ℕ} (h : n ≤ m) (k : ℕ) :
    iterateFrobenius p n R k ≫ truncation p R h = truncation p R h ≫ iterateFrobenius p m R k :=
  coordinateHopfAlgebra_hom_ext p n R fun i ↦ by simp

/-- The Verschiebung commutes with the iterated Frobenius: `F^k ∘ v = v ∘ F^k`. -/
@[reassoc]
theorem iterateFrobenius_comp_verschiebung (k : ℕ) :
    iterateFrobenius p (n + 1) R k ≫ verschiebung p R n =
      verschiebung p R n ≫ iterateFrobenius p n R k :=
  coordinateHopfAlgebra_hom_ext p (n + 1) R fun j ↦ by
    cases j using Fin.cases <;> simp [Fact.out (p := p.Prime) |>.ne_zero]

/-- The iterated Verschiebung commutes with the iterated Frobenius: `F^l ∘ v^k = v^k ∘ F^l`. -/
@[reassoc]
theorem iterateFrobenius_comp_iterateVerschiebung (k l : ℕ) :
    iterateFrobenius p (n + k) R l ≫ iterateVerschiebung p R n k =
      iterateVerschiebung p R n k ≫ iterateFrobenius p n R l :=
  coordinateHopfAlgebra_hom_ext p (n + k) R fun j ↦ by
    induction j using fin_add_cases n k with
    | hlt j hj =>
      simp [iterateVerschiebung_hom_X_of_lt p R n k j hj, Fact.out (p := p.Prime) |>.ne_zero]
    | haddNat i => simp

end Frobenius

section Kernel

variable [CharP R p]

open _root_.CommHopfAlgCat _root_.TauCeti.CommHopfAlgCat

/-- **The truncation `r : W_{n'}^m → W_n^m`** of finite Witt groups, for `n ≤ n'`: the
restriction of the truncation `TauCeti.WittGroup.truncation`, as a morphism of coordinate Hopf
algebras from `W_n^m` to `W_{n'}^m`
(`TauCeti.WittGroup.mkQuotient_comp_frobeniusKernelTruncation`). -/
def frobeniusKernelTruncation {n n' : ℕ} (h : n ≤ n') (m : ℕ) :
    frobeniusKernelHopfAlgebra p n R m ⟶ frobeniusKernelHopfAlgebra p n' R m :=
  quotientMap _ _ (truncation p R h) <| by
    rw [← kernelHopfIdeal_comp, iterateFrobenius_comp_truncation]
    exact kernelHopfIdeal_comp_le _ _

/-- The truncation of finite Witt groups is the restriction of the truncation of Witt groups:
`ι ∘ r = r ∘ ι` for the inclusions `ι : W_n^m ↪ W_n`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_frobeniusKernelTruncation {n n' : ℕ} (h : n ≤ n') (m : ℕ) :
    mkQuotient _ _ ≫ frobeniusKernelTruncation p R h m = truncation p R h ≫ mkQuotient _ _ :=
  mkQuotient_comp_quotientMap _ _ _ _

/-- The truncation of finite Witt groups sends the class of a function on `W_n` to the class of
its pullback along the truncation. -/
@[simp]
theorem frobeniusKernelTruncation_hom_mk {n n' : ℕ} (h : n ≤ n') (m : ℕ)
    (y : coordinateHopfAlgebra p n R) :
    (frobeniusKernelTruncation p R h m).hom
        (Ideal.Quotient.mk (kernelHopfIdeal (iterateFrobenius p n R m)).toIdeal y) =
      Ideal.Quotient.mk (kernelHopfIdeal (iterateFrobenius p n' R m)).toIdeal
        ((truncation p R h).hom y) :=
  quotientMap_mk _ _ _ _ y

/-- Truncating finite Witt groups to the same length is the identity. -/
@[simp]
theorem frobeniusKernelTruncation_refl (n m : ℕ) :
    frobeniusKernelTruncation p R (le_refl n) m = 𝟙 _ := by
  ext1
  simp

/-- Truncations of finite Witt groups compose. -/
@[reassoc (attr := simp)]
theorem frobeniusKernelTruncation_comp_frobeniusKernelTruncation {n n' n'' : ℕ} (h : n ≤ n')
    (h' : n' ≤ n'') (m : ℕ) :
    frobeniusKernelTruncation p R h m ≫ frobeniusKernelTruncation p R h' m =
      frobeniusKernelTruncation p R (h.trans h') m := by
  ext1
  simp

/-- **The Verschiebung `v : W_n^m → W_{n+1}^m`** of finite Witt groups: the restriction of the
Verschiebung `TauCeti.WittGroup.verschiebung`, as a morphism of coordinate Hopf algebras from
`W_{n+1}^m` to `W_n^m` (`TauCeti.WittGroup.mkQuotient_comp_frobeniusKernelVerschiebung`). -/
def frobeniusKernelVerschiebung (n m : ℕ) :
    frobeniusKernelHopfAlgebra p (n + 1) R m ⟶ frobeniusKernelHopfAlgebra p n R m :=
  quotientMap _ _ (verschiebung p R n) <| by
    rw [← kernelHopfIdeal_comp, iterateFrobenius_comp_verschiebung]
    exact kernelHopfIdeal_comp_le _ _

/-- The Verschiebung of finite Witt groups is the restriction of the Verschiebung of Witt
groups: `ι ∘ v = v ∘ ι` for the inclusions `ι : W_n^m ↪ W_n`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_frobeniusKernelVerschiebung (n m : ℕ) :
    mkQuotient _ _ ≫ frobeniusKernelVerschiebung p R n m = verschiebung p R n ≫ mkQuotient _ _ :=
  mkQuotient_comp_quotientMap _ _ _ _

/-- The coordinate map of the Verschiebung `v : W_n^m → W_{n+1}^m` of finite Witt groups is
surjective: like the Verschiebung of Witt groups (`TauCeti.WittGroup.verschiebung_surjective`), it
is a closed immersion. -/
theorem frobeniusKernelVerschiebung_surjective (n m : ℕ) :
    Function.Surjective (frobeniusKernelVerschiebung p R n m).hom :=
  quotientMap_surjective _ _ _ _ (verschiebung_surjective p R n)

/-- **The iterated Verschiebung `v^k : W_n^m → W_{n+k}^m`** of finite Witt groups: the restriction
of the iterated Verschiebung `TauCeti.WittGroup.iterateVerschiebung`, as a morphism of coordinate
Hopf algebras from `W_{n+k}^m` to `W_n^m`
(`TauCeti.WittGroup.mkQuotient_comp_frobeniusKernelIterateVerschiebung`). -/
def frobeniusKernelIterateVerschiebung (n k m : ℕ) :
    frobeniusKernelHopfAlgebra p (n + k) R m ⟶ frobeniusKernelHopfAlgebra p n R m :=
  quotientMap _ _ (iterateVerschiebung p R n k) <| by
    rw [← kernelHopfIdeal_comp, iterateFrobenius_comp_iterateVerschiebung]
    exact kernelHopfIdeal_comp_le _ _

/-- The iterated Verschiebung of finite Witt groups is the restriction of the iterated
Verschiebung of Witt groups: `ι ∘ v^k = v^k ∘ ι` for the inclusions `ι : W_n^m ↪ W_n`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_frobeniusKernelIterateVerschiebung (n k m : ℕ) :
    mkQuotient _ _ ≫ frobeniusKernelIterateVerschiebung p R n k m =
      iterateVerschiebung p R n k ≫ mkQuotient _ _ :=
  mkQuotient_comp_quotientMap _ _ _ _

/-- The iterated Verschiebung of finite Witt groups sends the class of a function on `W_{n+k}` to
the class of its pullback along the iterated Verschiebung. -/
@[simp]
theorem frobeniusKernelIterateVerschiebung_hom_mk (n k m : ℕ)
    (y : coordinateHopfAlgebra p (n + k) R) :
    (frobeniusKernelIterateVerschiebung p R n k m).hom
        (Ideal.Quotient.mk (kernelHopfIdeal (iterateFrobenius p (n + k) R m)).toIdeal y) =
      Ideal.Quotient.mk (kernelHopfIdeal (iterateFrobenius p n R m)).toIdeal
        ((iterateVerschiebung p R n k).hom y) :=
  quotientMap_mk _ _ _ _ y

/-- The single iterated Verschiebung of finite Witt groups is the Verschiebung. -/
@[simp]
theorem frobeniusKernelIterateVerschiebung_one (n m : ℕ) :
    frobeniusKernelIterateVerschiebung p R n 1 m = frobeniusKernelVerschiebung p R n m := by
  ext1
  simp

/-- The coordinate map of the iterated Verschiebung `v^k : W_n^m → W_{n+k}^m` of finite Witt
groups is surjective: it is a closed immersion. -/
theorem frobeniusKernelIterateVerschiebung_surjective (n k m : ℕ) :
    Function.Surjective (frobeniusKernelIterateVerschiebung p R n k m).hom :=
  quotientMap_surjective _ _ _ _ (iterateVerschiebung_surjective p R n k)

/-- **The inclusion `i : W_n^m ↪ W_n^{m'}`** of finite Witt groups, for `m ≤ m'`, as a morphism
of coordinate Hopf algebras from `W_n^{m'}` to `W_n^m`: it is compatible with the inclusions of
both groups into `W_n` (`TauCeti.WittGroup.mkQuotient_comp_frobeniusKernelInclusion`). -/
def frobeniusKernelInclusion (n : ℕ) {m m' : ℕ} (h : m ≤ m') :
    frobeniusKernelHopfAlgebra p n R m' ⟶ frobeniusKernelHopfAlgebra p n R m :=
  quotientMapOfLe _ (kernelHopfIdeal_iterateFrobenius_antitone p n R h)

/-- The inclusion of finite Witt groups commutes with their inclusions into `W_n`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_frobeniusKernelInclusion (n : ℕ) {m m' : ℕ} (h : m ≤ m') :
    mkQuotient _ _ ≫ frobeniusKernelInclusion p R n h = mkQuotient _ _ :=
  mkQuotient_comp_quotientMapOfLe _ (kernelHopfIdeal_iterateFrobenius_antitone p n R h)

/-- The inclusion of finite Witt groups sends the class of a function on `W_n` modulo `W_n^{m'}`
to its class modulo `W_n^m`. -/
@[simp]
theorem frobeniusKernelInclusion_hom_mk (n : ℕ) {m m' : ℕ} (h : m ≤ m')
    (y : coordinateHopfAlgebra p n R) :
    (frobeniusKernelInclusion p R n h).hom
        (Ideal.Quotient.mk (kernelHopfIdeal (iterateFrobenius p n R m')).toIdeal y) =
      Ideal.Quotient.mk (kernelHopfIdeal (iterateFrobenius p n R m)).toIdeal y :=
  quotientMapOfLe_mk _ (kernelHopfIdeal_iterateFrobenius_antitone p n R h) y

/-- The inclusion of a finite Witt group into itself is the identity. -/
@[simp]
theorem frobeniusKernelInclusion_refl (n m : ℕ) :
    frobeniusKernelInclusion p R n (le_refl m) = 𝟙 _ :=
  quotientMapOfLe_refl _ _

/-- Inclusions of finite Witt groups compose: `W_n^m ↪ W_n^{m'} ↪ W_n^{m''}` is the inclusion
`W_n^m ↪ W_n^{m''}`. -/
@[reassoc (attr := simp)]
theorem frobeniusKernelInclusion_comp_frobeniusKernelInclusion (n : ℕ) {m m' m'' : ℕ}
    (h : m ≤ m') (h' : m' ≤ m'') :
    frobeniusKernelInclusion p R n h' ≫ frobeniusKernelInclusion p R n h =
      frobeniusKernelInclusion p R n (h.trans h') :=
  quotientMapOfLe_comp _ (kernelHopfIdeal_iterateFrobenius_antitone p n R h')
    (kernelHopfIdeal_iterateFrobenius_antitone p n R h)

/-- The coordinate map of the inclusion `W_n^m ↪ W_n^{m'}` is surjective: the inclusion is a
closed immersion. -/
theorem frobeniusKernelInclusion_surjective (n : ℕ) {m m' : ℕ} (h : m ≤ m') :
    Function.Surjective (frobeniusKernelInclusion p R n h).hom :=
  quotientMapOfLe_surjective _ (kernelHopfIdeal_iterateFrobenius_antitone p n R h)

/-- **The Frobenius `f : W_n^{m+k} → W_n^m`** of finite Witt groups: the iterated Frobenius `F^k`
of `W_n` maps `W_n^{m+k}` into `W_n^m`. As a morphism of coordinate Hopf algebras from `W_n^m`
to `W_n^{m+k}`, it sends the class of each coordinate `X_i` to the class of `X_i^{p^k}`
(`TauCeti.WittGroup.mkQuotient_comp_frobeniusKernelIterateFrobenius`). -/
def frobeniusKernelIterateFrobenius (n m k : ℕ) :
    frobeniusKernelHopfAlgebra p n R m ⟶ frobeniusKernelHopfAlgebra p n R (m + k) :=
  quotientMap _ _ (iterateFrobenius p n R k) <| by
    rw [← kernelHopfIdeal_comp, ← iterateFrobenius_add]

/-- The Frobenius of finite Witt groups is the restriction of the iterated Frobenius of `W_n`:
`ι ∘ f = F^k ∘ ι` for the inclusions `ι : W_n^m ↪ W_n`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_frobeniusKernelIterateFrobenius (n m k : ℕ) :
    mkQuotient _ _ ≫ frobeniusKernelIterateFrobenius p R n m k =
      iterateFrobenius p n R k ≫ mkQuotient _ _ :=
  mkQuotient_comp_quotientMap _ _ _ _

/-- The Frobenius of finite Witt groups sends the class of a function on `W_n` to the class of its
pullback along the iterated Frobenius. -/
@[simp]
theorem frobeniusKernelIterateFrobenius_hom_mk (n m k : ℕ) (y : coordinateHopfAlgebra p n R) :
    (frobeniusKernelIterateFrobenius p R n m k).hom
        (Ideal.Quotient.mk (kernelHopfIdeal (iterateFrobenius p n R m)).toIdeal y) =
      Ideal.Quotient.mk (kernelHopfIdeal (iterateFrobenius p n R (m + k))).toIdeal
        ((iterateFrobenius p n R k).hom y) :=
  quotientMap_mk _ _ _ _ y

/-- The Frobenius `f : W_n^m → W_n^m` of exponent `0` is the identity. -/
@[simp]
theorem frobeniusKernelIterateFrobenius_zero (n m : ℕ) :
    frobeniusKernelIterateFrobenius p R n m 0 = 𝟙 _ := by
  ext1
  simp

/-- **`i ∘ f = F^k`**: the Frobenius `f : W_n^{m+k} → W_n^m` followed by the inclusion
`i : W_n^m ↪ W_n^{m+k}` is the restriction of `F^k` to `W_n^{m+k}`. -/
theorem mkQuotient_comp_frobeniusKernelInclusion_comp_frobeniusKernelIterateFrobenius
    (n m k : ℕ) :
    mkQuotient _ _ ≫ frobeniusKernelInclusion p R n (Nat.le_add_right m k) ≫
        frobeniusKernelIterateFrobenius p R n m k =
      iterateFrobenius p n R k ≫ mkQuotient _ _ := by
  simp

/-- **`f ∘ i = F^k`**: the inclusion `i : W_n^m ↪ W_n^{m+k}` followed by the Frobenius
`f : W_n^{m+k} → W_n^m` is the restriction of `F^k` to `W_n^m`. -/
theorem mkQuotient_comp_frobeniusKernelIterateFrobenius_comp_frobeniusKernelInclusion
    (n m k : ℕ) :
    mkQuotient _ _ ≫ frobeniusKernelIterateFrobenius p R n m k ≫
        frobeniusKernelInclusion p R n (Nat.le_add_right m k) =
      iterateFrobenius p n R k ≫ mkQuotient _ _ := by
  simp

/-- **`r ∘ v = v ∘ r`** on finite Witt groups: truncation commutes with Verschiebung. -/
@[reassoc]
theorem frobeniusKernelTruncation_comp_frobeniusKernelVerschiebung {n n' : ℕ} (h : n ≤ n')
    (m : ℕ) :
    frobeniusKernelTruncation p R (Nat.succ_le_succ h) m ≫ frobeniusKernelVerschiebung p R n' m =
      frobeniusKernelVerschiebung p R n m ≫ frobeniusKernelTruncation p R h m := by
  ext1
  simpa using truncation_comp_verschiebung_assoc p R n h _

/-- The Verschiebung commutes with the inclusions of finite Witt groups, so the `W_n^m` form a
direct system under `v` and `i`. -/
@[reassoc]
theorem frobeniusKernelInclusion_comp_frobeniusKernelVerschiebung (n : ℕ) {m m' : ℕ}
    (h : m ≤ m') :
    frobeniusKernelInclusion p R (n + 1) h ≫ frobeniusKernelVerschiebung p R n m =
      frobeniusKernelVerschiebung p R n m' ≫ frobeniusKernelInclusion p R n h := by
  ext1
  simp

/-- The truncation commutes with the inclusions of finite Witt groups. -/
@[reassoc]
theorem frobeniusKernelInclusion_comp_frobeniusKernelTruncation {n n' : ℕ} (h : n ≤ n')
    {m m' : ℕ} (hm : m ≤ m') :
    frobeniusKernelInclusion p R n hm ≫ frobeniusKernelTruncation p R h m =
      frobeniusKernelTruncation p R h m' ≫ frobeniusKernelInclusion p R n' hm := by
  ext1
  simp

/-- The Verschiebung commutes with the Frobenius of finite Witt groups. -/
@[reassoc]
theorem frobeniusKernelIterateFrobenius_comp_frobeniusKernelVerschiebung (n m k : ℕ) :
    frobeniusKernelIterateFrobenius p R (n + 1) m k ≫ frobeniusKernelVerschiebung p R n (m + k) =
      frobeniusKernelVerschiebung p R n m ≫ frobeniusKernelIterateFrobenius p R n m k := by
  ext1
  simp [iterateFrobenius_comp_verschiebung_assoc]

/-- The truncation commutes with the Frobenius of finite Witt groups. -/
@[reassoc]
theorem frobeniusKernelIterateFrobenius_comp_frobeniusKernelTruncation {n n' : ℕ} (h : n ≤ n')
    (m k : ℕ) :
    frobeniusKernelIterateFrobenius p R n m k ≫ frobeniusKernelTruncation p R h (m + k) =
      frobeniusKernelTruncation p R h m ≫ frobeniusKernelIterateFrobenius p R n' m k := by
  ext1
  simp [iterateFrobenius_comp_truncation_assoc]

end Kernel

end WittGroup

end TauCeti
