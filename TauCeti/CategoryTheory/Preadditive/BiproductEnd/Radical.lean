/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Artinian.Defs
public import TauCeti.CategoryTheory.Preadditive.BiproductEnd.Matrix
public import TauCeti.CategoryTheory.Preadditive.Radical.Quotient.Category
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.LittleWedderburn
import TauCeti.LinearAlgebra.Matrix.Nilpotent.Ratio
import TauCeti.RingTheory.Jacobson.TNilpotent
import TauCeti.RingTheory.LocalRing.Residue
import TauCeti.RingTheory.Nilpotent.Pi

/-!
# The endomorphism ring of a biproduct modulo its radical

Let `b` be a bilimit bicone whose summands are `n k` copies of `t k` for each `k` in a finite type,
and suppose every morphism `t k ⟶ t l` with `k ≠ l` is radical. This holds when the `t k` are
pairwise non-isomorphic objects with local endomorphism rings
(`TauCeti.pairwise_jacobsonRadical_eq_top`), the indecomposable objects of a Krull–Schmidt
category. Then the radical quotient of the endomorphism ring of `M = ⨁ₖ t k ^ (n k)` is a product of
matrix rings over the radical quotients of the `End (t k)`:

`End M ⧸ rad (End M) ≃ ∏ₖ Mat_{n k}(End (t k) ⧸ rad (End (t k)))`

(`CategoryTheory.Limits.Bicone.IsBilimit.quotientJacobsonEndRingEquivPiMatrix`). The entry `(i, j)`
of the `k`-th matrix is the residue of the component of an endomorphism from the copy `j` to the
copy `i` of `t k`. In the quotient category `C ⧸ J(C)` the summands become orthogonal and their
endomorphism rings become the radical quotients, so this is the matrix description of the
endomorphism ring of a biproduct of orthogonal objects
(`CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivPiMatrix`) read in `C ⧸ J(C)`.

When the `End (t k)` are local, the `End (t k) ⧸ rad` are division rings. If moreover `End M` is
finite, they are finite fields `𝔽_{Q_k}`, the kernel of `End M → ∏ₖ Mat_{n k}(𝔽_{Q_k})` is the
nilpotent radical, and counting nilpotent endomorphisms and automorphisms of `M` gives

`#{nilpotent φ ∈ End M} / #Aut M = ∏ₖ Q_k ^ (n k (n k - 1)) / #GL_{n k}(𝔽_{Q_k})`

(`CategoryTheory.Limits.Bicone.IsBilimit.natCard_isNilpotent_div_natCard_units_end`). This is the
ratio by which a nilpotent endomorphism of a coherent sheaf on a curve over a finite field is
weighted when the mass of nilpotent pairs is written as an exponential of counts of absolutely
indecomposable sheaves.

## Main results

* `TauCeti.homOrthogonal_quotientFunctor_obj_jacobsonRadicalIdeal`: objects with only radical
  morphisms between distinct members become orthogonal in `C ⧸ J(C)`.
* `CategoryTheory.Limits.Bicone.IsBilimit.quotientJacobsonEndRingEquivPiMatrix`: the radical
  quotient of `End M` as a product of matrix rings.
* `CategoryTheory.Limits.Bicone.IsBilimit.endRingHomPiMatrixQuotientJacobson`: the corresponding
  surjection `End M →+* ∏ₖ Mat_{n k}(End (t k) ⧸ rad)`, with kernel the Jacobson radical
  (`CategoryTheory.Limits.Bicone.IsBilimit.ker_endRingHomPiMatrixQuotientJacobson`).
* `CategoryTheory.Limits.Bicone.IsBilimit.isNilpotent_iff_forall_isNilpotent`: when `End M` is
  Artinian, an endomorphism is nilpotent exactly when all its residue matrices are.
* `CategoryTheory.Limits.Bicone.IsBilimit.natCard_isNilpotent_div_natCard_units_end`: the ratio
  of nilpotent endomorphisms to automorphisms.

## References

* O. Schiffmann, *Indecomposable vector bundles and stable Higgs bundles over smooth projective
  curves*, Ann. of Math. **183** (2016), 297–362, §2.2, Lemma 2.4 and Corollary 2.5.
* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press (1995), Section V.7.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

variable {C : Type*} [Category C] [Preadditive C]

/-- If every morphism between distinct members of a family `t` is radical, the images of the `t k`
in the quotient category `C ⧸ J(C)` have no nonzero morphisms between distinct members. -/
theorem homOrthogonal_quotientFunctor_obj_jacobsonRadicalIdeal {κ : Type*} {t : κ → C}
    (hrad : Pairwise fun k l ↦ jacobsonRadical (t k) (t l) = ⊤) :
    HomOrthogonal fun k ↦ (jacobsonRadicalIdeal C).quotientFunctor.obj (t k) := by
  intro k l hkl
  have h0 (f : (jacobsonRadicalIdeal C).quotientFunctor.obj (t k) ⟶
      (jacobsonRadicalIdeal C).quotientFunctor.obj (t l)) : f = 0 := by
    obtain ⟨f, rfl⟩ := (jacobsonRadicalIdeal C).quotientFunctor.map_surjective f
    rw [MorphismIdeal.quotientFunctor_map_eq_zero_iff, jacobsonRadicalIdeal_hom, hrad hkl]
    trivial
  exact ⟨fun f g ↦ (h0 f).trans (h0 g).symm⟩

/-- Every morphism between distinct members of a family of pairwise non-isomorphic objects with
local endomorphism rings is radical. -/
theorem pairwise_jacobsonRadical_eq_top {κ : Type*} {t : κ → C}
    (ht : ∀ k, IsLocalRing (End (t k))) (hne : Pairwise fun k l ↦ IsEmpty (t k ≅ t l)) :
    Pairwise fun k l ↦ jacobsonRadical (t k) (t l) = ⊤ := fun k l hkl ↦
  have := ht k
  have := ht l
  jacobsonRadical_eq_top (hne hkl)

end TauCeti

namespace CategoryTheory.Limits.Bicone.IsBilimit

open TauCeti

variable {C : Type*} [Category C] [Preadditive C]
variable {κ : Type*} [Fintype κ] {t : κ → C}

section Matrix

variable {n : κ → Type*} [∀ k, Fintype (n k)] {b : Bicone fun p : Σ k, n k ↦ t p.1}

/-- The image of a finite bilimit bicone in the quotient category `C ⧸ J(C)` is a bilimit bicone.
Mathlib's preservation of finite biproducts by additive functors is stated for index types in
`Type`, so it does not apply to the universe-polymorphic index `Σ k, n k`. -/
private noncomputable def isBilimitMapBiconeQuotientFunctor (hb : b.IsBilimit) :
    ((jacobsonRadicalIdeal C).quotientFunctor.mapBicone b).IsBilimit :=
  isBilimitOfTotal _ <| by
    -- The components of the image bicone are the images of the components of `b`.
    have h : ∑ j, (jacobsonRadicalIdeal C).quotientFunctor.map (b.π j) ≫
        (jacobsonRadicalIdeal C).quotientFunctor.map (b.ι j) =
          𝟙 ((jacobsonRadicalIdeal C).quotientFunctor.obj b.pt) := by
      simp only [← Functor.map_comp, ← Functor.map_sum, IsBilimit.total hb, Functor.map_id]
    exact h

/-- The matrix description of the endomorphism ring of the cone point in the quotient category
`C ⧸ J(C)`, where the summands are orthogonal. -/
private noncomputable def quotientCategoryEndRingEquivPiMatrix (hb : b.IsBilimit)
    (hrad : Pairwise fun k l ↦ jacobsonRadical (t k) (t l) = ⊤) :
    End ((jacobsonRadicalIdeal C).quotientFunctor.obj b.pt) ≃+*
      ∀ k, Matrix (n k) (n k) (End ((jacobsonRadicalIdeal C).quotientFunctor.obj (t k))) :=
  (isBilimitMapBiconeQuotientFunctor hb).endRingEquivPiMatrix
    (homOrthogonal_quotientFunctor_obj_jacobsonRadicalIdeal hrad)

private theorem quotientCategoryEndRingEquivPiMatrix_apply_asHom (hb : b.IsBilimit)
    (hrad : Pairwise fun k l ↦ jacobsonRadical (t k) (t l) = ⊤)
    (φ : End ((jacobsonRadicalIdeal C).quotientFunctor.obj b.pt)) (k : κ) (i j : n k) :
    (quotientCategoryEndRingEquivPiMatrix hb hrad φ k i j).asHom =
      (jacobsonRadicalIdeal C).quotientFunctor.map (b.ι ⟨k, j⟩) ≫ φ.asHom ≫
        (jacobsonRadicalIdeal C).quotientFunctor.map (b.π ⟨k, i⟩) := by
  unfold quotientCategoryEndRingEquivPiMatrix
  exact endRingEquivPiMatrix_apply_asHom (b := (jacobsonRadicalIdeal C).quotientFunctor.mapBicone b)
    (t := fun k ↦ (jacobsonRadicalIdeal C).quotientFunctor.obj (t k)) _ _ φ k i j

/-- **The radical quotient of the endomorphism ring of a biproduct.** Let the summands of a
bilimit bicone be `n k` copies of `t k` for each `k`, with every morphism `t k ⟶ t l` radical for
`k ≠ l`. The radical quotient of the endomorphism ring of the cone point is the product of the
matrix rings `Matrix (n k) (n k) (End (t k) ⧸ Ring.jacobson (End (t k)))`. The entry at `(i, j)`
of the matrix at `k` is the residue of the component `b.ι ⟨k, j⟩ ≫ φ ≫ b.π ⟨k, i⟩`
(`CategoryTheory.Limits.Bicone.IsBilimit.quotientJacobsonEndRingEquivPiMatrix_mk`). -/
noncomputable def quotientJacobsonEndRingEquivPiMatrix (hb : b.IsBilimit)
    (hrad : Pairwise fun k l ↦ jacobsonRadical (t k) (t l) = ⊤) :
    End b.pt ⧸ Ring.jacobson (End b.pt) ≃+*
      ∀ k, Matrix (n k) (n k) (End (t k) ⧸ Ring.jacobson (End (t k))) :=
  (quotientJacobsonEndRingEquiv b.pt).trans <|
    (quotientCategoryEndRingEquivPiMatrix hb hrad).trans <|
    RingEquiv.piCongrRight fun k ↦ (quotientJacobsonEndRingEquiv (t k)).symm.mapMatrix

/-- The entry at `(i, j)` of the matrix at `k` of the residue class of an endomorphism `φ` is the
residue class of the component of `φ` from the copy `j` to the copy `i` of `t k`. -/
@[simp]
theorem quotientJacobsonEndRingEquivPiMatrix_mk (hb : b.IsBilimit)
    (hrad : Pairwise fun k l ↦ jacobsonRadical (t k) (t l) = ⊤) (φ : End b.pt) (k : κ)
    (i j : n k) :
    hb.quotientJacobsonEndRingEquivPiMatrix hrad (Ideal.Quotient.mk _ φ) k i j =
      Ideal.Quotient.mk _ (End.of (b.ι ⟨k, j⟩ ≫ φ.asHom ≫ b.π ⟨k, i⟩)) := by
  rw [quotientJacobsonEndRingEquivPiMatrix, RingEquiv.trans_apply, RingEquiv.trans_apply,
    quotientJacobsonEndRingEquiv_mk, RingEquiv.piCongrRight_apply, RingEquiv.mapMatrix_apply,
    Matrix.map_apply, RingEquiv.symm_apply_eq, quotientJacobsonEndRingEquiv_mk]
  ext
  simp [quotientCategoryEndRingEquivPiMatrix_apply_asHom]

variable [∀ k, DecidableEq (n k)]

/-- **The residue matrices of an endomorphism of a biproduct.** For a bilimit bicone with `n k`
summands equal to `t k`, and every morphism `t k ⟶ t l` radical for `k ≠ l`, this is the ring map
sending an endomorphism `φ` of the cone point to the matrices of residue classes of its components
`b.ι ⟨k, j⟩ ≫ φ ≫ b.π ⟨k, i⟩`. It is surjective with kernel the Jacobson radical of `End b.pt`. -/
noncomputable def endRingHomPiMatrixQuotientJacobson (hb : b.IsBilimit)
    (hrad : Pairwise fun k l ↦ jacobsonRadical (t k) (t l) = ⊤) :
    End b.pt →+* ∀ k, Matrix (n k) (n k) (End (t k) ⧸ Ring.jacobson (End (t k))) :=
  (hb.quotientJacobsonEndRingEquivPiMatrix hrad).toRingHom.comp (Ideal.Quotient.mk _)

/-- The entry at `(i, j)` of the matrix at `k` of an endomorphism `φ` is the residue class of the
component of `φ` from the copy `j` to the copy `i` of `t k`. -/
@[simp]
theorem endRingHomPiMatrixQuotientJacobson_apply (hb : b.IsBilimit)
    (hrad : Pairwise fun k l ↦ jacobsonRadical (t k) (t l) = ⊤) (φ : End b.pt) (k : κ)
    (i j : n k) :
    hb.endRingHomPiMatrixQuotientJacobson hrad φ k i j =
      Ideal.Quotient.mk _ (End.of (b.ι ⟨k, j⟩ ≫ φ.asHom ≫ b.π ⟨k, i⟩)) :=
  hb.quotientJacobsonEndRingEquivPiMatrix_mk hrad φ k i j

/-- Every family of matrices of residue classes comes from an endomorphism of the cone point. -/
theorem endRingHomPiMatrixQuotientJacobson_surjective (hb : b.IsBilimit)
    (hrad : Pairwise fun k l ↦ jacobsonRadical (t k) (t l) = ⊤) :
    Function.Surjective (hb.endRingHomPiMatrixQuotientJacobson hrad) :=
  (hb.quotientJacobsonEndRingEquivPiMatrix hrad).surjective.comp Ideal.Quotient.mk_surjective

/-- The kernel of the residue matrices of endomorphisms is the Jacobson radical of `End b.pt`. -/
@[simp]
theorem ker_endRingHomPiMatrixQuotientJacobson (hb : b.IsBilimit)
    (hrad : Pairwise fun k l ↦ jacobsonRadical (t k) (t l) = ⊤) :
    RingHom.ker (hb.endRingHomPiMatrixQuotientJacobson hrad) = Ring.jacobson (End b.pt) := by
  rw [endRingHomPiMatrixQuotientJacobson,
    RingHom.ker_comp_of_injective _ (hb.quotientJacobsonEndRingEquivPiMatrix hrad).injective,
    Ideal.mk_ker]

/-- **Nilpotence is detected modulo the radical.** If the endomorphism ring of the cone point is
Artinian, an endomorphism is nilpotent exactly when each of its residue matrices is nilpotent. -/
theorem isNilpotent_iff_forall_isNilpotent [IsArtinianRing (End b.pt)] (hb : b.IsBilimit)
    (hrad : Pairwise fun k l ↦ jacobsonRadical (t k) (t l) = ⊤) {φ : End b.pt} :
    IsNilpotent φ ↔ ∀ k, IsNilpotent (hb.endRingHomPiMatrixQuotientJacobson hrad φ k) := by
  rw [← Pi.isNilpotent_iff]
  refine ⟨fun h ↦ h.map _, fun ⟨m, hm⟩ ↦ ?_⟩
  -- The power `φ ^ m` lies in the Jacobson radical, which is nilpotent in an Artinian ring.
  have hmem : φ ^ m ∈ Ring.jacobson (End b.pt) := by
    rw [← hb.ker_endRingHomPiMatrixQuotientJacobson hrad, RingHom.mem_ker, map_pow, hm]
  obtain ⟨l, hl⟩ :=
    (IsLeftTNilpotent.of_isNilpotent (IsArtinianRing.isNilpotent_jacobson _)).isNilpotent hmem
  exact ⟨m * l, by rw [pow_mul, hl]⟩

end Matrix

section Count

variable {n : κ → ℕ} {b : Bicone fun p : Σ k, Fin (n k) ↦ t p.1}

omit [Fintype κ] in
/-- A summand that occurs at least once in a biproduct with a finite endomorphism ring has a finite
endomorphism ring: `φ ↦ b.π a ≫ φ ≫ b.ι a` embeds `End (t k)` into `End b.pt`. -/
private theorem finite_end_of_ne_zero [Finite (End b.pt)] {k : κ} (hk : n k ≠ 0) :
    Finite (End (t k)) := by
  have hk' := Nat.pos_of_ne_zero hk
  refine Finite.of_injective (fun φ : End (t k) ↦
    (End.of (b.π ⟨k, ⟨0, hk'⟩⟩ ≫ φ.asHom ≫ b.ι ⟨k, ⟨0, hk'⟩⟩) : End b.pt)) fun φ ψ h ↦ ?_
  have h' := congrArg (fun χ : End b.pt ↦ b.ι ⟨k, ⟨0, hk'⟩⟩ ≫ χ.asHom ≫ b.π ⟨k, ⟨0, hk'⟩⟩) h
  ext
  simpa using h'

/-- **The ratio of nilpotent endomorphisms to automorphisms of a biproduct.** Let `M` be the cone
point of a bilimit bicone with `n k` summands equal to `t k`, where the `t k` are pairwise
non-isomorphic objects with local endomorphism rings, and suppose `End M` is finite. Write
`𝔽_{Q_k} = End (t k) ⧸ rad (End (t k))`, a finite field when `n k ≠ 0`. Then

`#{nilpotent φ ∈ End M} / #Aut M = ∏ₖ Q_k ^ (n k (n k - 1)) / #GL_{n k}(𝔽_{Q_k})`.

A factor with `n k = 0` is `1`. -/
theorem natCard_isNilpotent_div_natCard_units_end [Finite (End b.pt)] (hb : b.IsBilimit)
    (ht : ∀ k, IsLocalRing (End (t k))) (hne : Pairwise fun k l ↦ IsEmpty (t k ≅ t l)) :
    (Nat.card {φ : End b.pt // IsNilpotent φ} : ℚ) / Nat.card (End b.pt)ˣ =
      ∏ k, (Nat.card (End (t k) ⧸ Ring.jacobson (End (t k))) : ℚ) ^ (n k * (n k - 1)) /
        Nat.card (GL (Fin (n k)) (End (t k) ⧸ Ring.jacobson (End (t k)))) := by
  classical
  have hrad := pairwise_jacobsonRadical_eq_top ht hne
  -- The factors with `n k = 0` are `1`, so the product runs over the summands that occur.
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun k ↦ n k ≠ 0),
    Fintype.prod_eq_one (fun k : {k // ¬n k ≠ 0} ↦ _) fun ⟨k, hk⟩ ↦ by
      rw [not_not] at hk
      have : Unique (GL (Fin (n k)) (End (t k) ⧸ Ring.jacobson (End (t k)))) := by
        rw [hk]; infer_instance
      simp [hk],
    mul_one]
  -- On the summands that occur, the residue rings are finite division rings, hence fields.
  have hfin (k : {k // n k ≠ 0}) : Finite (End (t k.val) ⧸ Ring.jacobson (End (t k.val))) :=
    have := finite_end_of_ne_zero (b := b) k.prop
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  -- Restrict the residue matrices to the summands that occur.
  let g : End b.pt →+* ∀ k : {k // n k ≠ 0},
      Matrix (Fin (n k.val)) (Fin (n k.val)) (End (t k.val) ⧸ Ring.jacobson (End (t k.val))) :=
    RingHom.pi fun k ↦ (Pi.evalRingHom _ k.val).comp (hb.endRingHomPiMatrixQuotientJacobson hrad)
  have hgs : Function.Surjective g := by
    intro y
    obtain ⟨φ, hφ⟩ := hb.endRingHomPiMatrixQuotientJacobson_surjective hrad
      fun k ↦ if hk : n k ≠ 0 then y ⟨k, hk⟩ else 0
    exact ⟨φ, funext fun k ↦ by simp [g, hφ, k.prop]⟩
  -- The kernel of `g` is the Jacobson radical, which is nil in the finite ring `End b.pt`.
  have hg (φ : End b.pt) (hφ : φ ∈ RingHom.ker g) : IsNilpotent φ := by
    have : IsArtinianRing (End b.pt) := isArtinian_of_finite
    refine (hb.isNilpotent_iff_forall_isNilpotent hrad).2 fun k ↦ ?_
    by_cases hk : n k = 0
    · exact ⟨1, by ext i; exact (Fin.cast hk i).elim0⟩
    · rw [RingHom.mem_ker] at hφ
      exact ⟨1, by simpa [g] using congrFun hφ ⟨k, hk⟩⟩
  let _ (k : {k // n k ≠ 0}) : Field (End (t k.val) ⧸ Ring.jacobson (End (t k.val))) :=
    have := ht k.val
    littleWedderburn _
  exact g.natCard_isNilpotent_div_natCard_units hgs hg

end Count

end CategoryTheory.Limits.Bicone.IsBilimit
