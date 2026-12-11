/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Periodic.Basic
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Periodic.Homology
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.Alternating.Append
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Determinant.Dual
import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The torsion of the transpose of a based two-periodic complex

Let `C` and `D` be two-periodic complexes of vector spaces over a field `F`, with ordered bases
`c i` and `e i` of the same lengths `n i`, such that the matrix of each differential of `D` is
the transpose of the matrix of the other differential of `C`:

`[D.d 0 1]_e = ([C.d 1 0]_c)ᵀ`,  `[D.d 1 0]_e = ([C.d 0 1]_c)ᵀ`.

This is how the based dual complex looks in coordinates: if `D` is the dual of `C`, with the
dual bases `e i` of the `c i` and each differential of `D` the transpose of the differential of
`C` in the opposite direction, then the matrices satisfy these equations. In a two-periodic
complex the transposes run again from even to odd and from odd to even degree, so the dual is
again a two-periodic complex, with no parity shift.

The homology of `D` is dual to that of `C`: a cycle of `D` and a cycle of `C` pair by the dot
product of their coordinates in `e i` and `c i`, and a boundary pairs to `0` with every cycle.
Choose bases `h i` of the homology of `C` and `h' i` of the homology of `D` represented by cycles
`z i` and `z' i` whose coordinates pair to the identity matrix. Then the torsion with based homology
(`HomologicalComplex.parityTorsionWithHomology`) of the dual complex is the inverse of that of `C`,
up to a sign
(`HomologicalComplex.parityTorsionWithHomology_eq_of_toMatrix_eq_transpose`):

`τ(D, e, h') = (-1) ^ ((r₀ + r₁) (m₀ + m₁)) · τ(C, c, h)⁻¹`,

where `r₀` and `r₁` are the ranks of the two differentials of `C` and `m₀`, `m₁` the dimensions of
its homology. Choose bases `b₀`, `b₁` of the boundaries of `C`, lifts `s₀`, `s₁` and cycles `z₀`,
`z₁` representing the homology bases, so that `u₀ = (b₀, z₀, s₀)` and `u₁ = (b₁, z₁, s₁)` are bases
of `C₀` and `C₁` in which the differentials send `s₀ ↦ b₁` and `s₁ ↦ b₀` and kill the rest. In the
dual bases `(β₀, ζ₀, σ₀)` and `(β₁, ζ₁, σ₁)` of `D₀` and `D₁` the transposed differentials send
`β₁ ↦ σ₀` and `β₀ ↦ σ₁` and kill the rest. So the `σ` span the boundaries of `D`, the `β` are
lifts, and the brackets of `D` are the determinants of `(σⱼ, z'ⱼ, βⱼ)`. The values of these
families on `(sⱼ, zⱼ, bⱼ)` form a lower unitriangular matrix, since `z'ⱼ` kills the boundaries `bⱼ`
and pairs with `zⱼ` to the identity, so each bracket of `D` is the inverse of the determinant of
`(sⱼ, zⱼ, bⱼ)`. Reversing the three blocks costs `(-1) ^ (r₁ m₀ + r₁ r₀ + m₀ r₀)` in even degree and
`(-1) ^ (r₀ m₁ + r₀ r₁ + m₁ r₁)` in odd degree, and the quotient of the two signs is the sign of
the formula. For the complex with `C₀ = F` and `C₁ = 0`, `τ(C, c, h) = [z₀ / c₀]⁻¹`, the dual
homology basis is represented by `[z₀ / c₀]⁻¹`, and `τ(D, e, h') = [z₀ / c₀] = τ(C, c, h)⁻¹`.

On an acyclic complex the homology vanishes and the sign is `1`, so the torsion of the dual complex
is the inverse of the torsion of `C`
(`HomologicalComplex.parityTorsion_eq_inv_of_toMatrix_eq_transpose`):

`τ(D, e) = τ(C, c)⁻¹`.

Both sides vanish when `C` is not acyclic, because `D` is acyclic exactly when `C` is
(`HomologicalComplex.acyclic_iff_of_toMatrix_eq_transpose`): transposition preserves the rank of
each differential. For instance the complex `F → F` given by multiplication by `a ≠ 0` from the odd
to the even degree has torsion `a⁻¹`, and its dual, multiplication by `a` from the even to the odd
degree, has torsion `a`.

A Floer complex can be read through its dual complex, for instance when the roles of the input
and output ends of the trajectories are exchanged; these formulas are the effect of that
dualization on the torsion of a based parity complex.

## Main results

* `HomologicalComplex.acyclic_iff_of_toMatrix_eq_transpose`: a based two-periodic complex whose
  differentials have the transposed matrices of those of `C` is acyclic exactly when `C` is.
* `HomologicalComplex.parityTorsionWithHomology_eq_of_toMatrix_eq_transpose`: with dual homology
  bases, its torsion with based homology is the inverse of that of `C`, up to the sign
  `(-1) ^ ((r₀ + r₁) (m₀ + m₁))`.
* `HomologicalComplex.parityTorsion_eq_inv_of_toMatrix_eq_transpose`: its torsion is the
  inverse of the torsion of `C`.

## References

* J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. 72 (1966), §3.
* V. Turaev, *Introduction to combinatorial torsions*, Birkhäuser 2001, §1.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), §2.
-/

public section

noncomputable section

open CategoryTheory Module
open scoped Matrix

namespace HomologicalComplex

variable {F : Type*} [Field F]

section LinearAlgebra

variable {ι V W : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- The identification of `W` with the dual of `V` sending the basis `e` to the dual basis of
`c`. -/
private abbrev pairingEquiv (c : Basis ι F V) (e : Basis ι F W) : W ≃ₗ[F] Dual F V :=
  e.equiv c.dualBasis (Equiv.refl ι)

/-- The pairing of `W` with `V` that makes `e` dual to `c` is the dot product of coordinates. -/
private theorem pairingEquiv_apply (c : Basis ι F V) (e : Basis ι F W) (x : W) (y : V) :
    pairingEquiv c e x y = e.equivFun x ⬝ᵥ c.equivFun y := by
  have hx : pairingEquiv c e x = ∑ k, e.repr x k • c.dualBasis k := by
    conv_lhs => rw [← e.sum_repr x]
    simp only [map_sum, map_smul, Basis.equiv_apply, Equiv.refl_apply]
  rw [hx]
  simp [dotProduct]

/-- Let `U = (β, ζ, σ)` be a basis of `V` in three blocks of lengths `p`, `m` and `q`, and let `φ`
be a family of functionals in three blocks: the dual functionals of the `σ`, then functionals
killing the `β` and dual to the `ζ`, then the dual functionals of the `β`. The matrix of values
of `φ` on the reversed basis `(σ, ζ, β)` is lower unitriangular, so the determinant of `φ` in a
dual basis is the inverse of the determinant of `(σ, ζ, β)`. -/
private theorem dualBasis_det_mul_det_rev {p m q : ℕ} (b : Basis (Fin (q + m + p)) F V)
    (U : Basis (Fin (p + m + q)) F V) (φ : Fin (q + m + p) → Dual F V)
    (hσ : ∀ a, φ (Fin.castAdd p (Fin.castAdd m a)) = U.dualBasis (Fin.natAdd (p + m) a))
    (hζb : ∀ k l, φ (Fin.castAdd p (Fin.natAdd q k)) (U (Fin.castAdd q (Fin.castAdd m l))) = 0)
    (hζz : ∀ k l, φ (Fin.castAdd p (Fin.natAdd q k)) (U (Fin.castAdd q (Fin.natAdd p l))) =
      if k = l then 1 else 0)
    (hβ : ∀ a, φ (Fin.natAdd (q + m) a) = U.dualBasis (Fin.castAdd q (Fin.castAdd m a))) :
    b.dualBasis.det φ * b.det (Fin.append (Fin.append (fun a ↦ U (Fin.natAdd (p + m) a))
      (fun a ↦ U (Fin.castAdd q (Fin.natAdd p a)))) fun a ↦ U (Fin.castAdd q (Fin.castAdd m a))) =
      1 := by
  set u := Fin.append (Fin.append (fun a ↦ U (Fin.natAdd (p + m) a))
    (fun a ↦ U (Fin.castAdd q (Fin.natAdd p a)))) fun a ↦ U (Fin.castAdd q (Fin.castAdd m a))
  have hP (i j : Fin (q + m + p)) (hij : i < j) : φ i (u j) = 0 := by
    rw [Fin.lt_def] at hij
    induction i using Fin.addCases with
    | left i => induction i using Fin.addCases with
      | left a => induction j using Fin.addCases with
        | left j => induction j using Fin.addCases <;>
          simp only [u, hσ, Fin.append_left, Fin.append_right, Basis.dualBasis_apply_self,
            Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at hij ⊢ <;>
          split_ifs <;> first | rfl | omega
        | right l =>
          simp only [u, hσ, Fin.append_right, Basis.dualBasis_apply_self, Fin.ext_iff,
            Fin.val_castAdd, Fin.val_natAdd] at hij ⊢; split_ifs <;> first | rfl | omega
      | right a => induction j using Fin.addCases with
        | left j => induction j using Fin.addCases with
          | left l => simp only [Fin.val_castAdd, Fin.val_natAdd] at hij; omega
          | right l =>
            simp only [u, Fin.append_left, Fin.append_right, hζz, Fin.ext_iff, Fin.val_castAdd,
              Fin.val_natAdd] at hij ⊢; split_ifs <;> first | rfl | omega
        | right l => simp only [u, Fin.append_right, hζb]
    | right a => induction j using Fin.addCases with
      | left j => induction j using Fin.addCases <;>
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hij <;> omega
      | right l =>
        simp only [u, hβ, Fin.append_right, Basis.dualBasis_apply_self, Fin.ext_iff,
          Fin.val_castAdd, Fin.val_natAdd] at hij ⊢; split_ifs <;> first | rfl | omega
  have hd (i : Fin (q + m + p)) : φ i (u i) = 1 := by
    induction i using Fin.addCases with
    | left i => induction i using Fin.addCases with
      | left a => simp only [u, hσ, Fin.append_left, Basis.dualBasis_apply_self, ↓reduceIte]
      | right a => simp only [u, Fin.append_left, Fin.append_right, hζz, ↓reduceIte]
    | right a => simp only [u, hβ, Fin.append_right, Basis.dualBasis_apply_self, ↓reduceIte]
  rw [Basis.dualBasis_det_mul_det, Matrix.det_of_isLowerTriangular]
  · exact Finset.prod_eq_one fun i _ ↦ hd i
  · exact fun i j hij ↦ hP i j (OrderDual.toDual_lt_toDual.1 hij)

/-- The determinant, in a basis `e` identified with the dual basis of `c`, of the family
`(σ, w, β)` is `(-1) ^ (p * m + p * q + m * q)` times the inverse of the determinant of `U` in `c`.
Here `U = (b, z, s)` is a basis in three blocks of lengths `p`, `m` and `q`, `σ` and `β` are the
blocks of its dual basis dual to `s` and `b`, and `w` is a family killing `b` and dual to `z`. -/
private theorem det_dualBasis_rev {N p m q : ℕ} (c : Basis (Fin N) F V) (e : Basis (Fin N) F W)
    (U : Basis (Fin (p + m + q)) F V) (w : Fin m → W)
    (hwb : ∀ k l, pairingEquiv c e (w k) (U (Fin.castAdd q (Fin.castAdd m l))) = 0)
    (hwz : ∀ k l, pairingEquiv c e (w k) (U (Fin.castAdd q (Fin.natAdd p l))) =
      if k = l then 1 else 0)
    (hN : N = q + m + p) (hN' : N = p + m + q) :
    e.det (Fin.append (Fin.append
        (fun a ↦ U.dualBasis.map (pairingEquiv c e).symm (Fin.natAdd (p + m) a)) w)
        (fun a ↦ U.dualBasis.map (pairingEquiv c e).symm (Fin.castAdd q (Fin.castAdd m a))) ∘
          Fin.cast hN) =
      (-1) ^ (p * m + p * q + m * q) * (c.det (U ∘ Fin.cast hN'))⁻¹ := by
  set Ψ := pairingEquiv c e
  set c' := c.reindex (finCongr hN)
  set V' : Fin (q + m + p) → W := Fin.append (Fin.append
    (fun a ↦ U.dualBasis.map Ψ.symm (Fin.natAdd (p + m) a)) w)
    (fun a ↦ U.dualBasis.map Ψ.symm (Fin.castAdd q (Fin.castAdd m a)))
  -- The determinant in `e` is the determinant of the images under `Ψ` in the dual basis of `c'`.
  have he : e.reindex (finCongr hN) = c'.dualBasis.map Ψ.symm :=
    Basis.eq_of_apply_eq fun k ↦ by
      refine Ψ.injective ?_
      rw [Basis.map_apply, LinearEquiv.apply_symm_apply, Basis.reindex_apply]
      simp only [Ψ, pairingEquiv, Basis.equiv_apply, Equiv.refl_apply]
      ext v
      simp [c']
  have h₁ : e.det (V' ∘ Fin.cast hN) = c'.dualBasis.det (Ψ ∘ V') := by
    -- `finCongr hN` is `Fin.cast hN` as an equivalence, as `Basis.det_reindex` needs.
    rw [show V' ∘ Fin.cast hN = V' ∘ (finCongr hN : _ → _) from rfl, ← Basis.det_reindex, he,
      Basis.det_map, LinearEquiv.symm_symm]
  set u : Fin (q + m + p) → V := Fin.append (Fin.append (fun a ↦ U (Fin.natAdd (p + m) a))
    (fun a ↦ U (Fin.castAdd q (Fin.natAdd p a)))) (fun a ↦ U (Fin.castAdd q (Fin.castAdd m a)))
  have h₂ : c'.dualBasis.det (Ψ ∘ V') * c'.det u = 1 :=
    dualBasis_det_mul_det_rev c' U (Ψ ∘ V') (fun a ↦ by simp [V'])
      (fun k l ↦ by simpa [V'] using hwb k l) (fun k l ↦ by simpa [V'] using hwz k l)
      (fun a ↦ by simp [V'])
  -- Reversing the three blocks of `u` gives `U`, at the cost of the sign.
  have h₃ : c'.det u = (-1) ^ (p * m + p * q + m * q) * c.det (U ∘ Fin.cast hN') := by
    have h := (c.reindex (finCongr hN')).det.map_append_append_rev
      (fun a ↦ U (Fin.castAdd q (Fin.castAdd m a))) (fun a ↦ U (Fin.castAdd q (Fin.natAdd p a)))
      (fun a ↦ U (Fin.natAdd (p + m) a))
    rw [Fin.append_castAdd_natAdd (f := fun j ↦ U (Fin.castAdd q j)),
      Fin.append_castAdd_natAdd (f := U), Basis.det_reindex, Basis.det_reindex,
      Units.smul_def] at h
    rw [show c'.det u = c.det (u ∘ (finCongr hN : _ → _)) from Basis.det_reindex _ _ _]
    exact h.trans (by simp; rfl)
  rw [h₁, eq_inv_of_mul_eq_one_left h₂, h₃, mul_inv, ← inv_pow, inv_neg, inv_one]

end LinearAlgebra


section DualBlocks

variable {κ V W V' W' : Type*}
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [AddCommGroup V'] [Module F V'] [AddCommGroup W'] [Module F W']
  {Ψ : W ≃ₗ[F] Dual F V} {Ψ' : W' ≃ₗ[F] Dual F V'} {f : V →ₗ[F] V'} {g : W' →ₗ[F] W}

/-- If a linear map `g` sends every vector of a basis `X` to `0` or into a family `y`, and every
member of `y` is the image of a vector of `X`, its image is spanned by `y`. -/
private theorem span_eq_range {ι'' : Type*} {y : ι'' → W} (X : Basis κ F W')
    (h₁ : ∀ a, ∃ k, g (X k) = y a) (h₂ : ∀ k, g (X k) = 0 ∨ g (X k) ∈ Set.range y) :
    Submodule.span F (Set.range y) = LinearMap.range g := by
  rw [X.range_eq_span_comp g]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨a, rfl⟩
    obtain ⟨k, hk⟩ := h₁ a
    exact Submodule.subset_span ⟨k, hk⟩
  · rintro _ ⟨k, rfl⟩
    rcases h₂ k with h | h
    · rw [Function.comp_apply, h]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span h

/-- The three-block form of `span_eq_range`: if `g` sends the first block of a basis `X` to `y`
and kills its other two blocks, its image is spanned by `y`. -/
private theorem span_eq_range_blocks {r a b : ℕ} (X : Basis (Fin (r + a + b)) F W')
    (y : Fin r → W) (h₁ : ∀ l, g (X (Fin.castAdd b (Fin.castAdd a l))) = y l)
    (h₂ : ∀ l, g (X (Fin.castAdd b (Fin.natAdd r l))) = 0)
    (h₃ : ∀ l, g (X (Fin.natAdd (r + a) l)) = 0) :
    Submodule.span F (Set.range y) = LinearMap.range g :=
  span_eq_range X (fun l ↦ ⟨_, h₁ l⟩) fun k ↦ by
    induction k using Fin.addCases with
    | left k => induction k using Fin.addCases with
      | left l => exact .inr ⟨l, (h₁ l).symm⟩
      | right l => exact .inl (h₂ l)
    | right l => exact .inl (h₃ l)

/-- Let `g` be the transpose of `f` under identifications `Ψ`, `Ψ'` with duals, and let
`U = (b, z, s)` and `U' = (b', z', s')` be bases in three blocks. If `f` kills `b` and `z` and sends
`s` to `b'`, then `g` sends the block of the dual basis of `U'` dual to `b'` to the block of the
dual basis of `U` dual to `s`, and kills the other two blocks. -/
private theorem map_dualBasis_blocks {p m q m' p' : ℕ} (hfg : ∀ y, Ψ (g y) = (Ψ' y).comp f)
    (U : Basis (Fin (p + m + q)) F V) (U' : Basis (Fin (q + m' + p')) F V')
    (hb : ∀ l, f (U (Fin.castAdd q (Fin.castAdd m l))) = 0)
    (hz : ∀ l, f (U (Fin.castAdd q (Fin.natAdd p l))) = 0)
    (hs : ∀ l, f (U (Fin.natAdd (p + m) l)) = U' (Fin.castAdd p' (Fin.castAdd m' l))) :
    (∀ a, g (U'.dualBasis.map Ψ'.symm (Fin.castAdd p' (Fin.castAdd m' a))) =
      U.dualBasis.map Ψ.symm (Fin.natAdd (p + m) a)) ∧
    (∀ a, g (U'.dualBasis.map Ψ'.symm (Fin.castAdd p' (Fin.natAdd q a))) = 0) ∧
    (∀ a, g (U'.dualBasis.map Ψ'.symm (Fin.natAdd (q + m') a)) = 0) := by
  -- `g` is the transpose of `f`, so its value on a dual basis vector is read off from `f`.
  have key (j : Fin (q + m' + p')) (x : W) (hx : ∀ k, U'.coord j (f (U k)) = Ψ x (U k)) :
      g (U'.dualBasis.map Ψ'.symm j) = x :=
    Ψ.injective (U.ext fun k ↦ by simp [hfg, hx])
  refine ⟨fun a ↦ key _ _ fun k ↦ ?_, fun a ↦ key _ 0 fun k ↦ ?_, fun a ↦ key _ 0 fun k ↦ ?_⟩ <;>
  · induction k using Fin.addCases with
    | left k => induction k using Fin.addCases <;>
        simp [hb, hz, Finsupp.single_apply, Fin.ext_iff] <;> omega
    | right k => simp [hs, Finsupp.single_apply]

end DualBlocks

variable {C D : HomologicalComplex (ModuleCat F) (ComplexShape.up (ZMod 2))} {n : ZMod 2 → ℕ}
  {c : ∀ i, Basis (Fin (n i)) F (C.X i)} {e : ∀ i, Basis (Fin (n i)) F (D.X i)}

/-- A based two-periodic complex `D` whose differentials have, in the bases `e`, the transposes
of the matrices of the differentials of `C` in the bases `c` is acyclic exactly when `C` is. -/
theorem acyclic_iff_of_toMatrix_eq_transpose
    (h₀₁ : LinearMap.toMatrix (e 0) (e 1) (D.d 0 1).hom =
      (LinearMap.toMatrix (c 1) (c 0) (C.d 1 0).hom)ᵀ)
    (h₁₀ : LinearMap.toMatrix (e 1) (e 0) (D.d 1 0).hom =
      (LinearMap.toMatrix (c 0) (c 1) (C.d 0 1).hom)ᵀ) :
    D.Acyclic ↔ C.Acyclic :=
  -- Transposition preserves the rank of the matrices of the differentials.
  acyclic_iff_of_finrank_range_add_eq c e <| by
    rw [LinearMap.finrank_range_eq_of_toMatrix_eq_transpose h₀₁,
      LinearMap.finrank_range_eq_of_toMatrix_eq_transpose h₁₀, add_comm]

/-- A based two-periodic complex `C` with based homology has bases `U₀ = (b₀, z₀, s₀)` of `C₀` and
`U₁ = (b₁, z₁, s₁)` of `C₁`, made of bases of the boundaries, cycles representing the homology
bases and lifts, in which the torsion is the ratio of the determinants of `U₁` and `U₀` and the
differentials send the lifts to the boundary bases. -/
private theorem exists_adaptedBasisWithHomology {m : ZMod 2 → ℕ}
    (h : ∀ i, Basis (Fin (m i)) F (C.homology i)) (z : ∀ i, Fin (m i) → C.cycles i)
    (hz : ∀ i l, C.homologyπ i (z i l) = h i l) :
    ∃ (p q : ℕ) (U₀ : Basis (Fin (p + m 0 + q)) F (C.X 0))
      (U₁ : Basis (Fin (q + m 1 + p)) F (C.X 1)) (hn₀ : n 0 = p + m 0 + q)
      (hn₁ : n 1 = q + m 1 + p),
      finrank F (LinearMap.range (C.d 1 0).hom) = p ∧
      finrank F (LinearMap.range (C.d 0 1).hom) = q ∧
      C.parityTorsionWithHomology c h =
        (c 1).det (U₁ ∘ Fin.cast hn₁) * ((c 0).det (U₀ ∘ Fin.cast hn₀))⁻¹ ∧
      (∀ l, U₀ (Fin.castAdd q (Fin.natAdd p l)) = C.iCycles 0 (z 0 l)) ∧
      (∀ l, U₁ (Fin.castAdd p (Fin.natAdd q l)) = C.iCycles 1 (z 1 l)) ∧
      (∀ l, (C.d 0 1).hom (U₀ (Fin.natAdd (p + m 0) l)) =
        U₁ (Fin.castAdd p (Fin.castAdd (m 1) l))) ∧
      (∀ l, (C.d 1 0).hom (U₁ (Fin.natAdd (q + m 1) l)) =
        U₀ (Fin.castAdd q (Fin.castAdd (m 0) l))) := by
  have hr₁₀ : (ComplexShape.up (ZMod 2)).Rel 1 0 := CharTwo.add_self_eq_zero 1
  have hr₀₁ : (ComplexShape.up (ZMod 2)).Rel 0 1 := zero_add 1
  -- Boundary bases and lifts, as opaque variables.
  obtain ⟨p, b₀, s₁, hs₁⟩ : ∃ p, ∃ b₀ : Basis (Fin p) F (LinearMap.range (C.d 1 0).hom),
      ∃ s₁ : Fin p → C.X 1, ∀ l, (C.d 1 0).hom (s₁ l) = b₀ l :=
    ⟨_, _, _, chosenBoundaryLift_spec C c 1 0⟩
  obtain ⟨q, b₁, s₀, hs₀⟩ : ∃ q, ∃ b₁ : Basis (Fin q) F (LinearMap.range (C.d 0 1).hom),
      ∃ s₀ : Fin q → C.X 0, ∀ l, (C.d 0 1).hom (s₀ l) = b₁ l :=
    ⟨_, _, _, chosenBoundaryLift_spec C c 0 1⟩
  have hn₀ := eq_add_add_of_homology c ((ComplexShape.up _).prev_eq' hr₁₀)
    ((ComplexShape.up _).next_eq' hr₀₁) b₀ (h 0) (z 0) (hz 0) b₁ s₀ hs₀
  have hn₁ := eq_add_add_of_homology c ((ComplexShape.up _).prev_eq' hr₀₁)
    ((ComplexShape.up _).next_eq' hr₁₀) b₁ (h 1) (z 1) (hz 1) b₀ s₁ hs₁
  -- The bracket families are bases, since their brackets are nonzero.
  have basis_of {j : ZMod 2} {N : ℕ} (v : Fin N → C.X j) (hN : n j = N)
      (hv : (c j).det (v ∘ Fin.cast hN) ≠ 0) : ∃ U : Basis (Fin N) F (C.X j), ⇑U = v := by
    have hb := (c j).is_basis_iff_det.2 (isUnit_iff_ne_zero.2 hv)
    exact ⟨(Basis.mk hb.1 hb.2.ge).reindex (finCongr hN), by ext; simp⟩
  have hB₀ := torsionBracketWithHomology_eq_det_append c ((ComplexShape.up _).prev_eq' hr₁₀)
    ((ComplexShape.up _).next_eq' hr₀₁) b₀ (h 0) (z 0) (hz 0) b₁ s₀ hs₀ hn₀
  have hB₁ := torsionBracketWithHomology_eq_det_append c ((ComplexShape.up _).prev_eq' hr₀₁)
    ((ComplexShape.up _).next_eq' hr₁₀) b₁ (h 1) (z 1) (hz 1) b₀ s₁ hs₁ hn₁
  obtain ⟨U₀, hU₀⟩ := basis_of _ hn₀ (hB₀ ▸ torsionBracketWithHomology_ne_zero _ _ _ _ _ _ _ _ _ _)
  obtain ⟨U₁, hU₁⟩ := basis_of _ hn₁ (hB₁ ▸ torsionBracketWithHomology_ne_zero _ _ _ _ _ _ _ _ _ _)
  refine ⟨p, q, U₀, U₁, hn₀, hn₁, by rw [finrank_eq_card_basis b₀, Fintype.card_fin],
    by rw [finrank_eq_card_basis b₁, Fintype.card_fin], ?_, fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_,
    fun l ↦ ?_⟩
  · rw [parityTorsionWithHomology_eq c h b₀ b₁ (z 0) (hz 0) (z 1) (hz 1) s₀ hs₀ s₁ hs₁, hB₀, hB₁,
      hU₀, hU₁]
  · rw [hU₀, Fin.append_left, Fin.append_right]
  · rw [hU₁, Fin.append_left, Fin.append_right]
  · rw [hU₀, hU₁, Fin.append_right, Fin.append_left, Fin.append_left, hs₀]
  · rw [hU₀, hU₁, Fin.append_right, Fin.append_left, Fin.append_left, hs₁]

/-- The torsion with based homology of the dual complex `D`, computed in bases `U₀`, `U₁` of `C`
as in `exists_adaptedBasisWithHomology`, for cycles `z'` of `D` pairing to the identity with the
cycles `z` that `U₀` and `U₁` contain. -/
private theorem parityTorsionWithHomology_eq_det_mul_det
    (h₀₁ : LinearMap.toMatrix (e 0) (e 1) (D.d 0 1).hom =
      (LinearMap.toMatrix (c 1) (c 0) (C.d 1 0).hom)ᵀ)
    (h₁₀ : LinearMap.toMatrix (e 1) (e 0) (D.d 1 0).hom =
      (LinearMap.toMatrix (c 0) (c 1) (C.d 0 1).hom)ᵀ)
    {m : ZMod 2 → ℕ} (h' : ∀ i, Basis (Fin (m i)) F (D.homology i))
    (z : ∀ i, Fin (m i) → C.cycles i) (z' : ∀ i, Fin (m i) → D.cycles i)
    (hz' : ∀ i l, D.homologyπ i (z' i l) = h' i l)
    (hzz' : ∀ i k l, (e i).equivFun (D.iCycles i (z' i k)) ⬝ᵥ
      (c i).equivFun (C.iCycles i (z i l)) = if k = l then 1 else 0)
    {p q : ℕ} (U₀ : Basis (Fin (p + m 0 + q)) F (C.X 0)) (U₁ : Basis (Fin (q + m 1 + p)) F (C.X 1))
    (hn₀ : n 0 = p + m 0 + q) (hn₁ : n 1 = q + m 1 + p)
    (hz₀ : ∀ l, U₀ (Fin.castAdd q (Fin.natAdd p l)) = C.iCycles 0 (z 0 l))
    (hz₁ : ∀ l, U₁ (Fin.castAdd p (Fin.natAdd q l)) = C.iCycles 1 (z 1 l))
    (hs₀ : ∀ l, (C.d 0 1).hom (U₀ (Fin.natAdd (p + m 0) l)) =
      U₁ (Fin.castAdd p (Fin.castAdd (m 1) l)))
    (hs₁ : ∀ l, (C.d 1 0).hom (U₁ (Fin.natAdd (q + m 1) l)) =
      U₀ (Fin.castAdd q (Fin.castAdd (m 0) l))) :
    D.parityTorsionWithHomology e h' =
      (-1) ^ (q * m 1 + q * p + m 1 * p) * ((c 1).det (U₁ ∘ Fin.cast hn₁))⁻¹ *
        ((-1) ^ (p * m 0 + p * q + m 0 * q) * ((c 0).det (U₀ ∘ Fin.cast hn₀))⁻¹)⁻¹ := by
  set Ψ₀ := pairingEquiv (c 0) (e 0)
  set Ψ₁ := pairingEquiv (c 1) (e 1)
  have hΨ₁₀ := LinearMap.congr_fun
    ((LinearMap.toMatrix_eq_transpose_iff (c 0) (c 1) (e 0) (e 1)).1 h₁₀)
  have hΨ₀₁ := LinearMap.congr_fun
    ((LinearMap.toMatrix_eq_transpose_iff (c 1) (c 0) (e 1) (e 0)).1 h₀₁)
  -- In the dual bases `W₀ = (β₀, ζ₀, σ₀)` and `W₁ = (β₁, ζ₁, σ₁)` of `D₀` and `D₁`, the
  -- differentials of `D` send `β₁ ↦ σ₀` and `β₀ ↦ σ₁` and kill the `ζ` and the `σ`.
  obtain ⟨hβ₁, hζ₁, hσ₁⟩ := map_dualBasis_blocks (Ψ := Ψ₀) (Ψ' := Ψ₁) hΨ₁₀ U₀ U₁
    (fun l ↦ by rw [← hs₁]; exact d_comp_d_apply C _ _ _ _)
    (fun l ↦ by rw [hz₀]; exact C.iCycles_d_apply 0 1 (z 0 l)) hs₀
  obtain ⟨hβ₀, hζ₀, hσ₀⟩ := map_dualBasis_blocks (Ψ := Ψ₁) (Ψ' := Ψ₀) hΨ₀₁ U₁ U₀
    (fun l ↦ by rw [← hs₀]; exact d_comp_d_apply C _ _ _ _)
    (fun l ↦ by rw [hz₁]; exact C.iCycles_d_apply 1 0 (z 1 l)) hs₁
  -- So the `σ` are bases of the boundaries of `D`, with lifts the `β`, and the brackets of `D` are
  -- the determinants of `(σⱼ, z'ⱼ, βⱼ)`.
  have hnD₀ : n 0 = q + m 0 + p := by omega
  have hnD₁ : n 1 = p + m 1 + q := by omega
  rw [parityTorsionWithHomology_eq e h'
      (Basis.ofSpanEq (Basis.linearIndependent _ |>.comp _ (Fin.natAdd_injective q (p + m 0)))
        (span_eq_range_blocks _ _ hβ₁ hζ₁ hσ₁))
      (Basis.ofSpanEq (Basis.linearIndependent _ |>.comp _ (Fin.natAdd_injective p (q + m 1)))
        (span_eq_range_blocks _ _ hβ₀ hζ₀ hσ₀)) (z' 0) (hz' 0) (z' 1) (hz' 1) _
      (fun a ↦ by rw [Basis.coe_ofSpanEq, Function.comp_apply, hβ₀]) _
      (fun a ↦ by rw [Basis.coe_ofSpanEq, Function.comp_apply, hβ₁]),
    torsionBracketWithHomology_eq_det_append _ _ _ _ _ _ _ _ _ _ hnD₁,
    torsionBracketWithHomology_eq_det_append _ _ _ _ _ _ _ _ _ _ hnD₀]
  simp only [Basis.coe_ofSpanEq, Function.comp_apply]
  -- The cycles `z'` kill the boundaries and pair with the cycles `z` to the identity.
  have hwb₀ (x : D.cycles 0) (v : C.X 1) : Ψ₀ (D.iCycles 0 x) ((C.d 1 0).hom v) = 0 := by
    have := hΨ₀₁ (D.iCycles 0 x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, D.iCycles_d_apply,
      map_zero] at this
    rw [← LinearMap.dualMap_apply, ← this, LinearMap.zero_apply]
  have hwb₁ (x : D.cycles 1) (v : C.X 0) : Ψ₁ (D.iCycles 1 x) ((C.d 0 1).hom v) = 0 := by
    have := hΨ₁₀ (D.iCycles 1 x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, D.iCycles_d_apply,
      map_zero] at this
    rw [← LinearMap.dualMap_apply, ← this, LinearMap.zero_apply]
  rw [det_dualBasis_rev (c 0) (e 0) U₀ _ (fun k l ↦ by rw [← hs₁]; exact hwb₀ _ _)
      (fun k l ↦ by rw [hz₀, pairingEquiv_apply]; exact hzz' 0 k l) hnD₀ hn₀,
    det_dualBasis_rev (c 1) (e 1) U₁ _ (fun k l ↦ by rw [← hs₀]; exact hwb₁ _ _)
      (fun k l ↦ by rw [hz₁, pairingEquiv_apply]; exact hzz' 1 k l) hnD₁ hn₁]

/-- **The torsion with based homology of the dual complex.** Let the differentials of a based
two-periodic complex `(D, e)` have the transposes of the matrices of the differentials of `(C, c)`
in the opposite directions, and let `h` and `h'` be bases of the homology of `C` and of `D`
represented by cycles `z` and `z'` whose coordinates pair to the identity matrix: the dot product of
the coordinates of `z' i k` in `e i` and of `z i l` in `c i` is `1` if `k = l` and `0` otherwise.
Then the torsion with based homology of `D` is the inverse of that of `C`, up to the sign
`(-1) ^ ((r₀ + r₁) (m₀ + m₁))`, where `r₀`, `r₁` are the ranks of the differentials of `C` and
`m₀`, `m₁` the dimensions of its homology. -/
theorem parityTorsionWithHomology_eq_of_toMatrix_eq_transpose
    (h₀₁ : LinearMap.toMatrix (e 0) (e 1) (D.d 0 1).hom =
      (LinearMap.toMatrix (c 1) (c 0) (C.d 1 0).hom)ᵀ)
    (h₁₀ : LinearMap.toMatrix (e 1) (e 0) (D.d 1 0).hom =
      (LinearMap.toMatrix (c 0) (c 1) (C.d 0 1).hom)ᵀ)
    {m : ZMod 2 → ℕ} (h : ∀ i, Basis (Fin (m i)) F (C.homology i))
    (h' : ∀ i, Basis (Fin (m i)) F (D.homology i))
    (z : ∀ i, Fin (m i) → C.cycles i) (hz : ∀ i l, C.homologyπ i (z i l) = h i l)
    (z' : ∀ i, Fin (m i) → D.cycles i) (hz' : ∀ i l, D.homologyπ i (z' i l) = h' i l)
    (hzz' : ∀ i k l, (e i).equivFun (D.iCycles i (z' i k)) ⬝ᵥ
      (c i).equivFun (C.iCycles i (z i l)) = if k = l then 1 else 0) :
    D.parityTorsionWithHomology e h' =
      (-1) ^ ((finrank F (LinearMap.range (C.d 0 1).hom) +
        finrank F (LinearMap.range (C.d 1 0).hom)) * (m 0 + m 1)) *
        (C.parityTorsionWithHomology c h)⁻¹ := by
  obtain ⟨p, q, U₀, U₁, hn₀, hn₁, hp, hq, hτ, hz₀, hz₁, hs₀, hs₁⟩ :=
    exists_adaptedBasisWithHomology (c := c) h z hz
  rw [hp, hq, hτ, parityTorsionWithHomology_eq_det_mul_det h₀₁ h₁₀ h' z z' hz' hzz' U₀ U₁ hn₀ hn₁
    hz₀ hz₁ hs₀ hs₁]
  -- The signs of the two reversals combine to `(-1) ^ ((q + p) * (m 0 + m 1))`.
  have hsign : ((-1 : F) ^ (q * m 1 + q * p + m 1 * p)) * ((-1) ^ (p * m 0 + p * q + m 0 * q))⁻¹ =
      (-1) ^ ((q + p) * (m 0 + m 1)) := by
    rw [← inv_pow, inv_neg, inv_one, ← pow_add,
      show q * m 1 + q * p + m 1 * p + (p * m 0 + p * q + m 0 * q) =
        (q + p) * (m 0 + m 1) + 2 * (p * q) by ring, pow_add, pow_mul (-1 : F) 2, neg_one_sq,
      one_pow, mul_one]
  rw [← hsign]
  ring

/-- **The torsion of the dual complex.** If the differentials of a based two-periodic complex
`(D, e)` have the transposes of the matrices of the differentials of `(C, c)` in the opposite
directions, then the torsion of `D` is the inverse of the torsion of `C`. Both sides vanish when
`C` is not acyclic. -/
theorem parityTorsion_eq_inv_of_toMatrix_eq_transpose
    (h₀₁ : LinearMap.toMatrix (e 0) (e 1) (D.d 0 1).hom =
      (LinearMap.toMatrix (c 1) (c 0) (C.d 1 0).hom)ᵀ)
    (h₁₀ : LinearMap.toMatrix (e 1) (e 0) (D.d 1 0).hom =
      (LinearMap.toMatrix (c 0) (c 1) (C.d 0 1).hom)ᵀ) :
    D.parityTorsion e = (C.parityTorsion c)⁻¹ := by
  by_cases hC : C.Acyclic
  swap
  · have hD : ¬D.Acyclic := (acyclic_iff_of_toMatrix_eq_transpose h₀₁ h₁₀).not.2 hC
    simp [parityTorsion_of_not_acyclic _ _ hC, parityTorsion_of_not_acyclic _ _ hD]
  have hD := (acyclic_iff_of_toMatrix_eq_transpose h₀₁ h₁₀).2 hC
  -- The homology vanishes; with empty homology bases the sign of the general formula is `1`.
  have (i : ZMod 2) : Subsingleton (C.homology i) :=
    ModuleCat.subsingleton_of_isZero (hC i).isZero_homology
  have (i : ZMod 2) : Subsingleton (D.homology i) :=
    ModuleCat.subsingleton_of_isZero (hD i).isZero_homology
  let b : ∀ i, Basis (Fin 0) F (C.homology i) := fun _ ↦ Basis.empty _
  let b' : ∀ i, Basis (Fin 0) F (D.homology i) := fun _ ↦ Basis.empty _
  rw [← parityTorsionWithHomology_eq_parityTorsion c b hC,
    ← parityTorsionWithHomology_eq_parityTorsion e b' hD,
    parityTorsionWithHomology_eq_of_toMatrix_eq_transpose h₀₁ h₁₀ b b' (fun _ ↦ Fin.elim0)
      (fun _ l ↦ l.elim0) (fun _ ↦ Fin.elim0) (fun _ l ↦ l.elim0) (fun _ k ↦ k.elim0)]
  simp

end HomologicalComplex
