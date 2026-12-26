/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Bilinear
public import TauCeti.Algebra.Homology.TotalComplex.UpNat.ModuleCat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Products of bicomplexes and of their total complexes

Let `K₁`, `K₂` and `K₀` be bicomplexes of modules over a commutative ring, indexed by `ℕ × ℕ` and
with cohomological differentials: the horizontal differential raises the first degree `s`, the
vertical one raises the second degree `t`, and they commute. A *pairing*
(`HomologicalComplex₂.Pairing`) is a family of bilinear maps

`μ : K₁^{s,t} × K₂^{s',t'} → K₀^{s+s',t+t'}`

obeying the Leibniz rule separately in the two directions, with the sign `(-1)ˢ` for the horizontal
differential and the sign `(-1)ᵗ` for the vertical one. The cochain bicomplexes of a simplicial
space, with the cup products of the simplicial and of the topological direction, are the motivating
example.

The differential of the total complex is `d a = d_h a + (-1)ˢ d_v a` on an element `a` of bidegree
`(s, t)`. With this convention `μ` itself is not a product of total complexes. Moving the vertical
degree `t` of the first factor past the horizontal degree `s'` of the second one costs a sign, and

`a * b = (-1)^{t s'} μ(a, b)`   for `a` of bidegree `(s, t)` and `b` of bidegree `(s', t')`

(`HomologicalComplex₂.Pairing.total`) obeys the Leibniz rule
`d (a * b) = d a * b + (-1)^{s + t} a * d b` (`HomologicalComplex₂.Pairing.d_total`). This sign is
motivated by Hatcher's account of the cohomological Serre spectral sequence, whose product on the
second page carries the sign `(-1)^{q p'}` of the same shape. That product is not computed here.

## Main definitions and results

* `HomologicalComplex₂.Pairing`: products of bicomplexes.
* `HomologicalComplex₂.Pairing.total`: the induced product of total complexes.
* `HomologicalComplex₂.Pairing.d_total`: its Leibniz rule.
* `HomologicalComplex₂.Pairing.homologyProduct`: the product on the cohomology of total complexes.
* `HomologicalComplex₂.Pairing.columnHomologyProduct`: the product on the vertical cohomology of
  the columns.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés*, Ann. of Math. 54 (1951), 425–505,
  Chapter II, for the products and their signs.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Sections 1.2 and 5.4.
* A. Hatcher, *Spectral Sequences in Algebraic Topology*, Chapter 1, for the sign `(-1)^{q p'}` of
  the product on the second page.
-/

public section

noncomputable section

open CategoryTheory Limits ComplexShape

universe v u

namespace HomologicalComplex₂

variable {R : Type u} [CommRing R]

/-- A **pairing of bicomplexes** `K₁ × K₂ → K₀` of modules: bilinear maps
`K₁^{s,t} × K₂^{s',t'} → K₀^{s+s',t+t'}` for which the horizontal and the vertical differentials are
both derivations, each with the sign of its own degree. The degrees `s''` and `t''` of the product
are variables, with the equations they satisfy as hypotheses, to avoid transports along equalities
of degrees. -/
@[ext]
structure Pairing (K₁ K₂ K₀ : HomologicalComplex₂ (ModuleCat.{v} R) (up ℕ) (up ℕ)) where
  /-- The product of elements of bidegrees `(s, t)` and `(s', t')`. -/
  μ (s t s' t' s'' t'' : ℕ) (hs : s + s' = s'') (ht : t + t' = t'') :
    (K₁.X s).X t →ₗ[R] (K₂.X s').X t' →ₗ[R] (K₀.X s'').X t''
  /-- The Leibniz rule for the horizontal differential. -/
  d_μ (s t s' t' s'' t'' : ℕ) (hs : s + s' = s'') (ht : t + t' = t'') (a : (K₁.X s).X t)
    (b : (K₂.X s').X t') :
    ((K₀.d s'' (s'' + 1)).f t'').hom (μ s t s' t' s'' t'' hs ht a b) =
      μ (s + 1) t s' t' (s'' + 1) t'' (by omega) ht (((K₁.d s (s + 1)).f t).hom a) b +
        (-1 : ℤ) ^ s • μ s t (s' + 1) t' (s'' + 1) t'' (by omega) ht a
          (((K₂.d s' (s' + 1)).f t').hom b)
  /-- The Leibniz rule for the vertical differential. -/
  X_d_μ (s t s' t' s'' t'' : ℕ) (hs : s + s' = s'') (ht : t + t' = t'') (a : (K₁.X s).X t)
    (b : (K₂.X s').X t') :
    ((K₀.X s'').d t'' (t'' + 1)).hom (μ s t s' t' s'' t'' hs ht a b) =
      μ s (t + 1) s' t' s'' (t'' + 1) hs (by omega) (((K₁.X s).d t (t + 1)).hom a) b +
        (-1 : ℤ) ^ t • μ s t s' (t' + 1) s'' (t'' + 1) hs (by omega) a
          (((K₂.X s').d t' (t' + 1)).hom b)

namespace Pairing

variable {K₁ K₂ K₀ : HomologicalComplex₂ (ModuleCat.{v} R) (up ℕ) (up ℕ)} (P : Pairing K₁ K₂ K₀)

/-- The product of the summand of bidegree `(s, t)` of the total complex of `K₁` with the total
complex of `K₂`, with the variables exchanged. -/
private def totalAux (s t q n : ℕ) (h : s + t + q = n) :
    (K₂.total (up ℕ)).X q →ₗ[R] (K₁.X s).X t →ₗ[R] (K₀.total (up ℕ)).X n :=
  (K₂.totalDesc (A := ModuleCat.of R ((K₁.X s).X t →ₗ[R] (K₀.total (up ℕ)).X n))
    fun s' t' h' ↦ ModuleCat.ofHom (((-1 : ℤ) ^ (t * s') •
      (P.μ s t s' t' (s + s') (t + t') rfl rfl).compr₂
        (K₀.ιTotal (up ℕ) (s + s') (t + t') n
          (by simp only [π_eq_add] at h' ⊢; omega)).hom).flip)).hom

/-- **The product of total complexes** induced by a pairing of bicomplexes. On elements `a` of
bidegree `(s, t)` and `b` of bidegree `(s', t')` it is `(-1)^{t s'} μ(a, b)`
(`HomologicalComplex₂.Pairing.total_ιTotal_ιTotal`). -/
def total (p q n : ℕ) (h : p + q = n) :
    (K₁.total (up ℕ)).X p →ₗ[R] (K₂.total (up ℕ)).X q →ₗ[R] (K₀.total (up ℕ)).X n :=
  (K₁.totalDesc (A := ModuleCat.of R ((K₂.total (up ℕ)).X q →ₗ[R] (K₀.total (up ℕ)).X n))
    fun s t h' ↦ ModuleCat.ofHom
      (P.totalAux s t q n (by simp only [π_eq_add] at h'; omega)).flip).hom

/-- The product of total complexes on homogeneous elements: `a * b = (-1)^{t s'} μ(a, b)` for `a` of
bidegree `(s, t)` and `b` of bidegree `(s', t')`. -/
theorem total_ιTotal_ιTotal {s t s' t' s'' t'' p q n : ℕ} (h : p + q = n) (hp : s + t = p)
    (hq : s' + t' = q) (hs : s + s' = s'') (ht : t + t' = t'')
    (a : (K₁.X s).X t) (b : (K₂.X s').X t') :
    P.total p q n h ((K₁.ιTotal (up ℕ) s t p hp).hom a) ((K₂.ιTotal (up ℕ) s' t' q hq).hom b) =
      (-1 : ℤ) ^ (t * s') • (K₀.ιTotal (up ℕ) s'' t'' n (by simp only [π_eq_add]; omega)).hom
        (P.μ s t s' t' s'' t'' hs ht a b) := by
  subst hs ht
  have e₁ : P.total p q n h ((K₁.ιTotal (up ℕ) s t p hp).hom a) =
      (P.totalAux s t q n (by omega)).flip a :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K₁.ι_totalDesc (c₁₂ := up ℕ) _ s t hp)) a
  have e₂ : P.totalAux s t q n (by omega) ((K₂.ιTotal (up ℕ) s' t' q hq).hom b) = _ :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K₂.ι_totalDesc (c₁₂ := up ℕ) _ s' t' hq)) b
  rw [e₁, LinearMap.flip_apply, e₂]
  -- both sides are now the summand of `totalAux`, a flipped and scaled composite, on `b` and `a`
  rfl

/-- **The Leibniz rule for the product of total complexes**:
`d (a * b) = d a * b + (-1)ᵖ a * d b` for `a` of total degree `p`. -/
theorem d_total (p q n : ℕ) (h : p + q = n) (a : (K₁.total (up ℕ)).X p)
    (b : (K₂.total (up ℕ)).X q) :
    ((K₀.total (up ℕ)).d n (n + 1)).hom (P.total p q n h a b) =
      P.total (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          (((K₁.total (up ℕ)).d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • P.total p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          (((K₂.total (up ℕ)).d q (q + 1)).hom b) := by
  induction a using K₁.total_induction with
  | zero => simp
  | add a a' ha ha' =>
    simp only [map_add, LinearMap.add_apply, ha, ha', smul_add]
    abel
  | ι s t hp a =>
    induction b using K₂.total_induction with
    | zero => simp
    | add b b' hb hb' =>
      simp only [map_add, hb, hb', smul_add]
      abel
    | ι s' t' hq b =>
      rw [π_eq_add] at hp hq
      rw [P.total_ιTotal_ιTotal h hp hq rfl rfl, map_zsmul,
        K₀.total_d_ιTotal_apply _ _ _ (by omega), K₁.total_d_ιTotal_apply _ _ _ hp,
        K₂.total_d_ιTotal_apply _ _ _ hq, P.d_μ, P.X_d_μ]
      simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply]
      rw [P.total_ιTotal_ιTotal (s'' := s + s' + 1) (t'' := t + t') _ (by omega) hq (by omega) rfl,
        P.total_ιTotal_ιTotal (s'' := s + s') (t'' := t + t' + 1) _ (by omega) hq rfl (by omega),
        P.total_ιTotal_ιTotal (s'' := s + s' + 1) (t'' := t + t') _ hp (by omega) (by omega) rfl,
        P.total_ιTotal_ιTotal (s'' := s + s') (t'' := t + t' + 1) _ hp (by omega) rfl (by omega)]
      have h₁ : (-1 : ℤ) ^ p * (-1) ^ (t * (s' + 1)) = (-1) ^ (t * s') * (-1) ^ s := by
        rw [← pow_add, ← pow_add, show p + t * (s' + 1) = t * s' + s + 2 * t by subst hp; ring,
          pow_add _ _ (2 * t), pow_mul]
        simp
      have h₂ : (-1 : ℤ) ^ s * (-1) ^ ((t + 1) * s') = (-1) ^ (t * s') * (-1) ^ (s + s') := by
        rw [← pow_add, ← pow_add]
        congr 1
        ring
      have h₃ : (-1 : ℤ) ^ p * ((-1) ^ s' * (-1) ^ (t * s')) =
          (-1) ^ (t * s') * ((-1) ^ (s + s') * (-1) ^ t) := by
        simp only [← pow_add]
        congr 1
        subst hp
        ring
      simp only [smul_add, smul_smul, h₁, h₂, h₃]
      abel

/-- **The product on the cohomology of the total complexes** induced by a pairing of bicomplexes. -/
abbrev homologyProduct (p q n : ℕ) (h : p + q = n) :
    (K₁.total (up ℕ)).homology p →ₗ[R] (K₂.total (up ℕ)).homology q →ₗ[R]
      (K₀.total (up ℕ)).homology n :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂ P.total P.d_total p q n h

/-- **The product on the vertical cohomology of the columns** induced by a pairing of bicomplexes,
`Hᵗ(K₁^{s,•}) × H^{t'}(K₂^{s',•}) → H^{t+t'}(K₀^{s+s',•})`: the class of `μ(a, b)` on the classes of
`a` and `b`, without sign. -/
abbrev columnHomologyProduct (s s' s'' : ℕ) (hs : s + s' = s'') (t t' t'' : ℕ) (ht : t + t' = t'') :
    (K₁.X s).homology t →ₗ[R] (K₂.X s').homology t' →ₗ[R] (K₀.X s'').homology t'' :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂
    (fun t t' t'' ht ↦ P.μ s t s' t' s'' t'' hs ht)
    (fun t t' t'' ht ↦ P.X_d_μ s t s' t' s'' t'' hs ht) t t' t'' ht

end Pairing

end HomologicalComplex₂
