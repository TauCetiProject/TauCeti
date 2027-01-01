/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeDA.Box.Hom
public import TauCeti.LowDimTopology.Bordered.TypeDA.Box.Tensor
public import TauCeti.LowDimTopology.Bordered.TypeDA.Restrict

/-!
# Homotopy invariance of `P ⊠_I Q` in its first factor

For type `DA` bimodules `^B P_A`, `^B P'_A` and `^A Q_C` over a ring of characteristic two, a
homomorphism `f : P → P'` induces a homomorphism `f ⊠ Q` of box tensor products taken over `R` on
all the generator pairs (`TauCeti.TypeDAHom.boxTypeDA`), and a homotopy `H` a homotopy `H ⊠ Q`.
This file passes these maps to the box tensor products `P ⊠_I Q` and `P' ⊠_I Q` over the
idempotents of `A` (`TauCeti.TypeDAStructure.boxTensorTypeDA`), the bimodules of glued bordered
three-manifolds, and deduces that `P ⊠_I Q` is invariant under homotopy equivalences of `P` whose
maps and homotopies are compatible with right idempotents.

Let `P` and `P'` be compatible with right idempotents `idemA` and `idemA'` of `A`
(`TauCeti.TypeDAStructure.IsRightIdemCompatible`), and let the idempotents of `A` be orthogonal.
The box tensor product `P ⊠_I Q` is the restriction of `P ⊠ Q` to the generators `(y, z)` with
matching idempotents `idemA y = Q.idem z`.

* **Closure.** If the coefficients of `f` are compatible with right idempotents from `idemA` to
  `idemA'` (`TauCeti.IsRightIdemCompatibleFamily`), then `f ⊠ Q` does not lead from a generator
  `(y, z)` of `P ⊠ Q` with matching idempotents to a generator `(y', z')` of `P' ⊠ Q` without
  (`TauCeti.TypeDAHom.boxTypeDA_coeff_eq_zero_of_isRightIdemCompatibleFamily`): the coefficient of
  `f ⊠ Q` is a sum over cuts and paths of coefficients of `f`. With no block, the path of generators
  of `Q` is constant and the length-zero coefficient of `f` preserves the right idempotents.
  Otherwise the last input of `f` is an entry of `Q` to `z'`, which lies in `A * ιA (Q.idem z')`,
  and `f` only sees it through its product with `ιA (idemA' y')`, which vanishes. The same holds for
  `H ⊠ Q` (`TauCeti.TypeDAHom.Homotopy.boxTypeDA_coeff_eq_zero_of_isRightIdemCompatibleFamily`).
* **The maps over the idempotents.** Hence `f ⊠ Q` restricts to a homomorphism `f ⊠_I Q` from
  `P ⊠_I Q` to `P' ⊠_I Q` (`TauCeti.TypeDAHom.boxTensorTypeDA`), and `H ⊠ Q` to a homotopy
  `H ⊠_I Q` (`TauCeti.TypeDAHom.Homotopy.boxTensorTypeDA`), by the restrictions
  `TauCeti.TypeDAHom.restrict` and `TauCeti.TypeDAHom.Homotopy.restrict`.
* **Composites and identities.** Restriction commutes with composites, the terms through
  generators without matching idempotents vanishing by closure, so
  `(g ∘ f) ⊠_I Q = (g ⊠_I Q) ∘ (f ⊠_I Q)` (`TauCeti.TypeDAHom.boxTensorTypeDA_comp`), and
  `id ⊠_I Q` is the identity (`TauCeti.TypeDAHom.boxTensorTypeDA_id`), as for `– ⊠ Q`.
* **Homotopy invariance.** For a homotopy `H` between `g ∘ f` and the identity of `P`, the homotopy
  `H ⊠_I Q` is one between `(g ⊠_I Q) ∘ (f ⊠_I Q)` and the identity of `P ⊠_I Q`
  (`TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxTensorTypeDA_eq_comp_add_id`).

As for `– ⊠ Q`, all the statements hold under either one-sided boundedness condition: `Q` is left
bounded (`TauCeti.TypeDAStructure.IsLeftBounded`), and nothing is asked of the arities of the
operations of `P` and `P'` and of the coefficients of the homomorphisms and homotopies; or these
vanish from some arity on, and nothing is asked of `Q`.

## Main definitions

* `TauCeti.TypeDAHom.boxTensorTypeDA`: the homomorphism `f ⊠_I Q` from `P ⊠_I Q` to `P' ⊠_I Q`.
* `TauCeti.TypeDAHom.Homotopy.boxTensorTypeDA`: the homotopy `H ⊠_I Q` between `f ⊠_I Q` and
  `g ⊠_I Q`.

## Main results

* `TauCeti.TypeDAHom.boxTypeDA_coeff_eq_zero_of_isRightIdemCompatibleFamily`: `f ⊠ Q` does not
  leave the generators with matching idempotents.
* `TauCeti.TypeDAHom.boxTensorTypeDA_comp`: `(g ∘ f) ⊠_I Q = (g ⊠_I Q) ∘ (f ⊠_I Q)`.
* `TauCeti.TypeDAHom.boxTensorTypeDA_id`: `id ⊠_I Q = id`.
* `TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxTensorTypeDA_eq_comp_add_id`: homotopy
  invariance of `P ⊠_I Q` in `P`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of type `DA` bimodules over the idempotents and their invariance under
  homotopy equivalences).
-/

public section

open Finset

namespace TauCeti

namespace TypeDAHom

variable {R A B C : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring C]
  [Algebra R C] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C} {S T : Type*} {ιB : S → B}
  {ιA : T → A} {Y Y' Y'' Z : Type*} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  [Fintype Y''] [DecidableEq Y''] [Fintype Z] [DecidableEq Z] {P : TypeDAStructure dA dB ιB Y}
  {P' : TypeDAStructure dA dB ιB Y'} {P'' : TypeDAStructure dA dB ιB Y''}
  (Q : TypeDAStructure dC dA ιA Z) [CharP R 2] {idemA : Y → T} {idemA' : Y' → T}
  {idemA'' : Y'' → T} (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
  (hP : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
  (hP' : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)

/-! ### Closure of the generators with matching idempotents -/

section Closure

include hιA in
/-- **`f ⊠ Q` does not leave the generators with matching idempotents.** If the coefficients of
`f` are compatible with right idempotents from `idemA` to `idemA'` and the idempotents of `A` are
orthogonal, the coefficient of `f ⊠ Q` from a generator `(y, z)` with `idemA y = Q.idem z` to a
generator `(y', z')` with `idemA' y' ≠ Q.idem z'` vanishes. -/
theorem boxTypeDA_coeff_eq_zero_of_isRightIdemCompatibleFamily (f : TypeDAHom P P')
    (hf : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hfc : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA') (n : ℕ) (c : Fin n → C)
    {p : Y × Z} {q : Y' × Z} (hp : idemA p.1 = Q.idem p.2) (hq : idemA' q.1 ≠ Q.idem q.2) :
    (f.boxTypeDA Q hdB hP hP' hf).coeff n c p q = 0 := by
  obtain ⟨K, hK⟩ := exists_forall_ge_boxTypeDA_coeff_eq_sum Q hdB hP hP' f hf n
  rw [hK K le_rfl]
  exact Q.sum_blockMatrix_eq_zero_of_isRightIdemCompatibleFamily f.coeff hfc hιA K n c hp hq

include hιA in
/-- **`H ⊠ Q` does not leave the generators with matching idempotents**, for a homotopy `H` whose
coefficients are compatible with right idempotents from `idemA` to `idemA'`, as for `f ⊠ Q`
(`TauCeti.TypeDAHom.boxTypeDA_coeff_eq_zero_of_isRightIdemCompatibleFamily`). -/
theorem Homotopy.boxTypeDA_coeff_eq_zero_of_isRightIdemCompatibleFamily {f g : TypeDAHom P P'}
    (H : f.Homotopy g) (hι : ∀ s, IsIdempotentElem (ιB s)) (hdι : ∀ s, dB (ιB s) = 0)
    (hf : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hg : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0)
    (hH : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → H.coeff k = 0)
    (hHc : IsRightIdemCompatibleFamily H.coeff ιA idemA idemA') (n : ℕ) (c : Fin n → C)
    {p : Y × Z} {q : Y' × Z} (hp : idemA p.1 = Q.idem p.2) (hq : idemA' q.1 ≠ Q.idem q.2) :
    (H.boxTypeDA Q hdB hP hP' hι hdι hf hg hH).coeff n c p q = 0 := by
  obtain ⟨K, hK⟩ := H.exists_forall_ge_boxTypeDA_coeff_eq_sum Q hdB hP hP' hι hdι hf hg hH n
  rw [hK K le_rfl]
  exact Q.sum_blockMatrix_eq_zero_of_isRightIdemCompatibleFamily H.coeff hHc hιA K n c hp hq

end Closure

/-! ### The homomorphism `f ⊠_I Q` -/

variable [DecidableEq T] (hPc : P.IsRightIdemCompatible ιA idemA)
  (hPc' : P'.IsRightIdemCompatible ιA idemA')

section Hom

/-- **The homomorphism `f ⊠_I Q` induced on box tensor products over the idempotents** by a
homomorphism `f : P → P'` of type `DA` bimodules whose coefficients are compatible with right
idempotents from `idemA` to `idemA'`, when `Q` is left bounded or the operations of `P` and `P'` and
the coefficients of `f` vanish from some arity on, from `P ⊠_I Q` to `P' ⊠_I Q`
(`TauCeti.TypeDAStructure.boxTensorTypeDA`): the restriction of `f ⊠ Q`
(`TauCeti.TypeDAHom.boxTypeDA`) to the generators with matching idempotents, which it does not leave
(`TauCeti.TypeDAHom.boxTypeDA_coeff_eq_zero_of_isRightIdemCompatibleFamily`). -/
noncomputable def boxTensorTypeDA (f : TypeDAHom P P')
    (hf : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hfc : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA') :
    TypeDAHom (P.boxTensorTypeDA Q hPc hιA hdB hP) (P'.boxTensorTypeDA Q hPc' hιA hdB hP') :=
  (f.boxTypeDA Q hdB hP hP' hf).restrict (P.boxTensorTypeDA_eq_restrict Q).symm
    (P'.boxTensorTypeDA_eq_restrict Q).symm fun n c _ _ hp hq =>
      boxTypeDA_coeff_eq_zero_of_isRightIdemCompatibleFamily Q hιA hdB hP hP' f hf hfc n c hp hq

/-- The coefficients of `f ⊠_I Q` are those of `f ⊠ Q` between generators with matching
idempotents. -/
@[simp]
theorem boxTensorTypeDA_coeff (f : TypeDAHom P P')
    (hf : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hfc : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA') (n : ℕ) (c : Fin n → C)
    (p : {p : Y × Z // idemA p.1 = Q.idem p.2}) (q : {q : Y' × Z // idemA' q.1 = Q.idem q.2}) :
    (f.boxTensorTypeDA Q hιA hdB hP hP' hPc hPc' hf hfc).coeff n c p q =
      (f.boxTypeDA Q hdB hP hP' hf).coeff n c p q := by
  rw [boxTensorTypeDA, restrict_coeff]

/-- **The identity induces the identity**: for idempotents `ιB s` that are idempotent cycles,
`id ⊠_I Q` is the identity homomorphism of `P ⊠_I Q`. -/
@[simp]
theorem boxTensorTypeDA_id (hι : ∀ s, IsIdempotentElem (ιB s)) (hdι : ∀ s, dB (ιB s) = 0) :
    (id P hι hdι).boxTensorTypeDA Q hιA hdB hP hP hPc hPc
        (.inr (exists_forall_ge_id_coeff_eq_zero P hι hdι))
    (isRightIdemCompatibleFamily_id hι hdι idemA) =
      id (P.boxTensorTypeDA Q hPc hιA hdB hP) hι hdι := by
  ext n c p q
  rw [boxTensorTypeDA_coeff, boxTypeDA_id Q hdB hP hι hdι,
    ← restrict_id (hU := (P.boxTensorTypeDA_eq_restrict Q).symm) hι hdι, restrict_coeff]

/-- **Composites go to composites**: `(g ∘ f) ⊠_I Q = (g ⊠_I Q) ∘ (f ⊠_I Q)` for homomorphisms
`f : P → P'` and `g : P' → P''` whose coefficients are compatible with right idempotents, when `Q`
is left bounded or the operations of the bimodules and these coefficients vanish from some arity on,
the idempotents `ιB s` being idempotent cycles. The composite of the restrictions only passes
through generators of `P' ⊠ Q` with matching idempotents, which `f ⊠ Q` does not leave. -/
theorem boxTensorTypeDA_comp (hP'' : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P''.coeff k = 0)
    (hPc'' : P''.IsRightIdemCompatible ιA idemA'') (hι : ∀ s, IsIdempotentElem (ιB s))
    (hdι : ∀ s, dB (ιB s) = 0) (g : TypeDAHom P' P'') (f : TypeDAHom P P')
    (hf : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hg : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0)
    (hfc : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA')
    (hgc : IsRightIdemCompatibleFamily g.coeff ιA idemA' idemA'') :
    (g.comp f hdB).boxTensorTypeDA Q hιA hdB hP hP'' hPc hPc''
        (or_exists_forall_ge_comp_coeff_eq_zero hdB hf hg)
        (isRightIdemCompatibleFamily_comp hdB hfc hgc) =
      (g.boxTensorTypeDA Q hιA hdB hP' hP'' hPc' hPc'' hg hgc).comp
        (f.boxTensorTypeDA Q hιA hdB hP hP' hPc hPc' hf hfc) hdB := by
  rw [boxTensorTypeDA, boxTensorTypeDA, boxTensorTypeDA, restrict_comp]
  ext n c p q
  rw [restrict_coeff, restrict_coeff, boxTypeDA_comp Q hdB hP hP' hP'' hι hdι g f hf hg]

end Hom

/-! ### The homotopy `H ⊠_I Q` -/

namespace Homotopy

variable {f g : TypeDAHom P P'} (H : f.Homotopy g) (hι : ∀ s, IsIdempotentElem (ιB s))
  (hdι : ∀ s, dB (ιB s) = 0) (hf : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
  (hg : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0)
  (hH : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → H.coeff k = 0)
  (hfc : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA')
  (hgc : IsRightIdemCompatibleFamily g.coeff ιA idemA idemA')
  (hHc : IsRightIdemCompatibleFamily H.coeff ιA idemA idemA')

/-- **The homotopy `H ⊠_I Q` between `f ⊠_I Q` and `g ⊠_I Q`** induced by a homotopy `H` between
homomorphisms `f` and `g` of type `DA` bimodules, for idempotents `ιB s` that are idempotent cycles
and coefficients of `f`, `g` and `H` compatible with right idempotents, when `Q` is left bounded or
the operations of `P` and `P'` and these coefficients vanish from some arity on: the restriction of
`H ⊠ Q` (`TauCeti.TypeDAHom.Homotopy.boxTypeDA`) to the generators with matching idempotents. -/
noncomputable def boxTensorTypeDA :
    (f.boxTensorTypeDA Q hιA hdB hP hP' hPc hPc' hf hfc).Homotopy
      (g.boxTensorTypeDA Q hιA hdB hP hP' hPc hPc' hg hgc) :=
  (H.boxTypeDA Q hdB hP hP' hι hdι hf hg hH).restrict fun n c _ _ hp hq =>
    boxTypeDA_coeff_eq_zero_of_isRightIdemCompatibleFamily Q hιA hdB hP hP' H hι hdι hf hg hH hHc
      n c hp hq

/-- The coefficients of `H ⊠_I Q` are those of `H ⊠ Q` between generators with matching
idempotents. -/
@[simp]
theorem boxTensorTypeDA_coeff (n : ℕ) (c : Fin n → C)
    (p : {p : Y × Z // idemA p.1 = Q.idem p.2}) (q : {q : Y' × Z // idemA' q.1 = Q.idem q.2}) :
    (H.boxTensorTypeDA Q hιA hdB hP hP' hPc hPc' hι hdι hf hg hH hfc hgc hHc).coeff n c p q =
      (H.boxTypeDA Q hdB hP hP' hι hdι hf hg hH).coeff n c p q := by
  rw [boxTensorTypeDA, restrict_coeff]

end Homotopy

/-! ### Homotopy invariance in the first factor -/

namespace Homotopy

/-- **Homotopy invariance of `P ⊠_I Q` in `P`.** Let `f : P → P'` and `g : P' → P` be homomorphisms
of type `DA` bimodules and `H` a homotopy between `g ∘ f` and the identity of `P`, all with
coefficients compatible with right idempotents, the idempotents `ιB s` being idempotent cycles and
those of `A` orthogonal. Suppose that `Q` is left bounded, or that the operations of `P` and `P'`
and these coefficients vanish from some arity on. Then `H ⊠_I Q` is a homotopy between
`(g ⊠_I Q) ∘ (f ⊠_I Q)` and the identity of `P ⊠_I Q`: `∂(H ⊠_I Q) = (g ⊠_I Q) ∘ (f ⊠_I Q) + id`.
Applied with `P` and `P'` in both orders, a homotopy equivalence from `P` to `P'` whose maps and
homotopies are compatible with right idempotents induces one from `P ⊠_I Q` to `P' ⊠_I Q`. -/
theorem morphismDifferential_boxTensorTypeDA_eq_comp_add_id (hι : ∀ s, IsIdempotentElem (ιB s))
    (hdι : ∀ s, dB (ιB s) = 0) {f : TypeDAHom P P'} {g : TypeDAHom P' P}
    (H : (g.comp f hdB).Homotopy (id P hι hdι))
    (hf : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hg : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0)
    (hH : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → H.coeff k = 0)
    (hfc : IsRightIdemCompatibleFamily f.coeff ιA idemA idemA')
    (hgc : IsRightIdemCompatibleFamily g.coeff ιA idemA' idemA)
    (hHc : IsRightIdemCompatibleFamily H.coeff ιA idemA idemA) (n : ℕ) (c : Fin n → C) :
    (P.boxTensorTypeDA Q hPc hιA hdB hP).morphismDifferential (P.boxTensorTypeDA Q hPc hιA hdB hP)
        (H.boxTensorTypeDA Q hιA hdB hP hP hPc hPc hι hdι
          (or_exists_forall_ge_comp_coeff_eq_zero hdB hf hg)
          (.inr (exists_forall_ge_id_coeff_eq_zero P hι hdι)) hH
          (isRightIdemCompatibleFamily_comp hdB hfc hgc)
          (isRightIdemCompatibleFamily_id hι hdι idemA) hHc).coeff n c =
      ((g.boxTensorTypeDA Q hιA hdB hP' hP hPc' hPc hg hgc).comp
          (f.boxTensorTypeDA Q hιA hdB hP hP' hPc hPc' hf hfc) hdB).coeff n c +
        (id (P.boxTensorTypeDA Q hPc hιA hdB hP) hι hdι).coeff n c := by
  rw [Homotopy.morphismDifferential_eq, boxTensorTypeDA_comp Q hιA hdB hP hP' hPc hPc' hP hPc hι hdι
    g f hf hg hfc hgc, boxTensorTypeDA_id]

end Homotopy

end TypeDAHom

end TauCeti
