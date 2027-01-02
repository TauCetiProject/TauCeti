/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
import TauCeti.Algebra.Regular.SMul
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.BilinearForm.Modular
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.Restrict
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.Dimension.Basis
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Symplectic bases of nondegenerate alternating forms

A nondegenerate alternating bilinear form `B` on a finite-dimensional vector space `V` over a
field has a **symplectic basis**: a basis `b` indexed by `Fin m ⊕ Fin m` in which the matrix of
`B` is the standard matrix `Matrix.J (Fin m) K`, so `B (b (inr a)) (b (inl a)) = 1`, every other
pair of basis vectors is orthogonal, and in particular `V` has even dimension `2 * m`.

The theorem is proved in a graded form. Suppose `V` is spanned by a family of subspaces
`W : ι → Submodule K V`, the index type carries an involution `σ`, and `B` pairs `W i` with `W j`
trivially unless `j = σ i`. Then the symplectic basis can be chosen to consist of vectors each
lying in some `W i`. The ungraded theorem is the case of a single subspace `⊤`. The graded form
is what a diagonalizable subgroup of a symplectic group needs: its weight spaces are paired by
inversion of characters, and a homogeneous symplectic basis is a symplectic change of coordinates
diagonalizing the subgroup.

The proof is the classical induction on dimension. A nonzero homogeneous vector `e ∈ W i` pairs
nontrivially with some homogeneous `f ∈ W (σ i)`, normalized to `B f e = 1`. The orthogonal
complement of `span {e, f}` has dimension two less, carries a nondegenerate restriction of `B`,
and is spanned by its intersections with the `W j`, because the projection
`u ↦ u - B f u • e + B e u • f` onto it preserves homogeneity. Adjoining `e` and `f` to a
homogeneous symplectic basis of the complement gives one of `V`. The facts about a single
hyperbolic pair `e, f`, and more generally about a family with Gram matrix `Matrix.J`, hold over
any commutative ring and are stated at that level.

## Main declarations

* `LinearMap.BilinForm.IsAlt.nondegenerate_iff_ne_zero_of_finrank_eq_two`: on a two-dimensional
  space an alternating form is nondegenerate exactly when it is nonzero, since a single
  hyperbolic pair already spans the plane.
* `LinearMap.BilinForm.IsAlt.restrict_nondegenerate_orthogonal_span_pair`: a nondegenerate
  alternating form stays nondegenerate on the orthogonal complement of a hyperbolic pair.
* `LinearMap.BilinForm.isCompl_span_range_orthogonal_of_apply_eq_J`: over any commutative ring, a
  family with Gram matrix `Matrix.J` spans a submodule complementary to its orthogonal complement.
* `LinearMap.BilinForm.IsRefl.exists_basis_toMatrix_eq_J_of_basis_orthogonal_span_range`: for a
  reflexive form, adjoining such a family to a symplectic basis of the orthogonal complement of
  its span gives a symplectic basis, over any commutative ring.
* `LinearMap.BilinForm.IsAlt.exists_basis_apply_eq_J_of_basis_orthogonal_span_pair`: adjoining a
  hyperbolic pair to a symplectic basis of the orthogonal complement of its span gives a
  symplectic basis.
* `LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J_of_iSup_eq_top`: **a nondegenerate
  alternating form on a compatibly graded space has a homogeneous symplectic basis.**
* `LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J`: **a nondegenerate alternating form has
  a symplectic basis.**
* `LinearMap.BilinForm.IsAlt.even_finrank_range_of_ker_eq`: a linear map whose kernel is the
  radical of an alternating form has even rank, by applying the symplectic-basis theorem on a
  complement of the radical.
* `LinearMap.BilinForm.IsAlt.finrank_ker_mod_two`: for an alternating form on a finite-dimensional
  vector space, the kernel and ambient space have the same dimension parity.
* `LinearMap.BilinForm.isAlt_of_toMatrix_eq_J`: a form with matrix `Matrix.J` in some basis is
  alternating, over any commutative ring.
* `LinearMap.BilinForm.nondegenerate_of_toMatrix_eq_J`: a finite basis in which `B` has matrix
  `Matrix.J` witnesses `B.Nondegenerate`.
* `LinearMap.BilinForm.isPerfPair_of_toMatrix_eq_J`: a form with matrix `Matrix.J` in some basis
  is a perfect pairing, over any commutative ring.
* `LinearMap.BilinForm.basis_toMatrix_mem_symplecticGroup_of_toMatrix_eq_J`: two symplectic bases
  of the same form differ by a symplectic matrix.
* `LinearMap.BilinForm.basis_det_eq_one_of_toMatrix_eq_J`: two symplectic bases of the same form
  have relative determinant `1`.
* `LinearMap.BilinForm.IsAlt.even_finrank`: a space carrying a nondegenerate alternating form has
  even dimension.
* `LinearMap.BilinForm.IsAlt.exists_basis_apply_eq_J_inl_zero_eq`: every nonzero vector is the
  vector at `inl 0` of some symplectic basis.
* `LinearMap.IsAlt.even_finrank_of_injective`: a space carrying an injective alternating map into
  a line has even dimension.
* `AlternatingMap.even_finrank_range_curryLeft`: an alternating map in two variables with values in
  the field has even rank.
* `LinearMap.even_finrank_range_of_skew`: in characteristic different from two, a linear map `f`
  has even rank if some pairing separating its range makes `(x, y) ↦ P (f x) y` skew-symmetric.

## References

* E. Artin, *Geometric Algebra* (1957), Theorem 3.7.
* S. Lang, *Algebra*, revised 3rd ed. (2002), Chapter XV, Theorem 8.1.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open Module Submodule

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- In a space spanned by a family of subspaces paired trivially by `B` except along an
involution `σ`, a nonzero vector of `W i` pairs nontrivially with some vector of `W (σ i)`. -/
theorem Nondegenerate.exists_mem_apply_ne_zero_of_iSup_eq_top {B : BilinForm R M}
    (hnd : B.Nondegenerate)
    {ι : Type*} {W : ι → Submodule R M} {σ : ι → ι} (hσ : Function.Involutive σ)
    (hW : ⨆ i, W i = ⊤) (horth : ∀ i j, j ≠ σ i → ∀ v ∈ W i, ∀ w ∈ W j, B v w = 0)
    {i : ι} {v : M} (hv : v ∈ W i) (hv0 : v ≠ 0) : ∃ w ∈ W (σ i), B w v ≠ 0 := by
  by_contra! hcon
  refine hv0 (hnd.2 v fun u => ?_)
  have hu : u ∈ ⨆ i, W i := hW ▸ mem_top
  refine iSup_induction (motive := fun u => B u v = 0) W hu (fun j u hu => ?_) (by simp)
    (fun x y hx hy => by simp [hx, hy])
  by_cases hj : j = σ i
  · exact hcon u (hj ▸ hu)
  · exact horth j i (fun hi => hj (by rw [hi, hσ])) u hu v hv

end CommSemiring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

variable {B : BilinForm R M} (hB : B.IsAlt) {e f : M} (hfe : B f e = 1)
include hB hfe

/-- The restriction of a nondegenerate alternating form to the orthogonal complement of the span
of a hyperbolic pair is nondegenerate. -/
theorem IsAlt.restrict_nondegenerate_orthogonal_span_pair (hnd : B.Nondegenerate) :
    (B.restrict (B.orthogonal (span R {e, f}))).Nondegenerate := by
  have hrefl : (B.restrict (B.orthogonal (span R {e, f}))).IsRefl := fun x y h => by
    rw [restrict_apply] at h ⊢
    exact hB.isRefl x y h
  refine (IsRefl.nondegenerate_iff_separatingLeft hrefl).2 fun z hz => ?_
  obtain ⟨hez, hfz⟩ : B e z = 0 ∧ B f z = 0 := by simpa [orthogonal] using z.property
  suffices key : (z : M) = 0 from Submodule.coe_eq_zero.1 key
  refine hnd.1 z fun u => ?_
  have hz' := hz ⟨_, hB.sub_smul_add_smul_mem_orthogonal_span_pair hfe u⟩
  simpa [← hB.neg_eq e z, ← hB.neg_eq f z, hez, hfz] using hz'

/-- If `e ∈ W i` and `f ∈ W (σ i)` form a hyperbolic pair, the orthogonal complement of their
span is spanned by its intersections with the `W j`. -/
private theorem IsAlt.iSup_comap_orthogonal_span_pair_eq_top {ι : Type*} {W : ι → Submodule R M}
    {σ : ι → ι} (hσ : Function.Involutive σ) (hW : ⨆ i, W i = ⊤)
    (horth : ∀ i j, j ≠ σ i → ∀ v ∈ W i, ∀ w ∈ W j, B v w = 0)
    {i : ι} (he : e ∈ W i) (hf : f ∈ W (σ i)) :
    ⨆ j, (W j).comap (B.orthogonal (span R {e, f})).subtype = ⊤ := by
  set Z := B.orthogonal (span R {e, f})
  set p : M →ₗ[R] M := LinearMap.id - (B f).smulRight e + (B e).smulRight f with hp_def
  have hpu : ∀ u, p u = u - B f u • e + B e u • f := fun u => by simp [hp_def]
  have hpZ : ∀ u, p u ∈ Z := fun u => by
    rw [hpu]
    exact hB.sub_smul_add_smul_mem_orthogonal_span_pair hfe u
  -- The projection of a homogeneous vector is homogeneous of the same degree, so the projection
  -- of every vector lies in the span of the graded pieces of `Z`.
  have hp : ∀ u, (⟨p u, hpZ u⟩ : Z) ∈ ⨆ j, (W j).comap Z.subtype := by
    intro u
    have hu : u ∈ ⨆ i, W i := hW ▸ mem_top
    refine iSup_induction (motive := fun u => (⟨p u, hpZ u⟩ : Z) ∈ ⨆ j, (W j).comap Z.subtype)
      W hu (fun j u hu => mem_iSup_of_mem j ?_) ?_ (fun x y hx hy => ?_)
    · have h1 : B f u • e ∈ W j := by
        by_cases hj : j = i
        · exact hj ▸ smul_mem _ _ he
        · rw [horth (σ i) j (fun h => hj (by rw [h, hσ])) f hf u hu, zero_smul]
          exact zero_mem _
      have h2 : B e u • f ∈ W j := by
        by_cases hj : j = σ i
        · exact hj ▸ smul_mem _ _ hf
        · rw [horth i j hj e he u hu, zero_smul]
          exact zero_mem _
      simpa [hpu] using add_mem (sub_mem hu h1) h2
    · have h0 : (⟨p 0, hpZ 0⟩ : Z) = 0 := Subtype.ext (map_zero p)
      rw [h0]
      exact zero_mem _
    · have hxy : (⟨p (x + y), hpZ _⟩ : Z) = ⟨p x, hpZ x⟩ + ⟨p y, hpZ y⟩ :=
        Subtype.ext (map_add p x y)
      rw [hxy]
      exact add_mem hx hy
  -- The projection fixes `Z` pointwise.
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨hez, hfz⟩ : B e z = 0 ∧ B f z = 0 := by simpa [Z, orthogonal] using z.property
  have hz : (⟨p z, hpZ z⟩ : Z) = z := Subtype.ext (by simp [hpu, hez, hfz])
  exact hz ▸ hp z

end CommRing

section Determinant

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Pairing a vector in the second half of a symplectic basis against an arbitrary
vector extracts the corresponding coordinate in the first half. -/
theorem apply_inr_eq_coord_of_toMatrix_eq_J {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Basis (ι ⊕ ι) R M} {B : BilinForm R M} (hb : B.toMatrix b = Matrix.J ι R) (i : ι) :
    B (b (.inr i)) = b.coord (.inl i) := by
  apply b.ext
  rintro (j | j) <;>
    simp [← toMatrix_apply, hb, Matrix.J, Matrix.one_apply]
  grind only [= Finsupp.single_apply]

/-- Pairing a vector in the first half of a symplectic basis against an arbitrary
vector extracts the negative of the corresponding coordinate in the second half. -/
theorem apply_inl_eq_neg_coord_of_toMatrix_eq_J {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Basis (ι ⊕ ι) R M} {B : BilinForm R M} (hb : B.toMatrix b = Matrix.J ι R) (i : ι) :
    B (b (.inl i)) = -b.coord (.inr i) := by
  apply b.ext
  rintro (j | j) <;>
    simp [← toMatrix_apply, hb, Matrix.J, Matrix.one_apply]
  grind only [= Finsupp.single_apply]

/-- The first half of a symplectic basis is isotropic. Its pairings with the second
half vanish off the diagonal and are units on the diagonal. -/
theorem coordinate_pairings_of_toMatrix_eq_J {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Basis (ι ⊕ ι) R M} {ω : BilinForm R M} (hb : ω.toMatrix b = Matrix.J ι R) :
    (∀ i j, ω (b (.inl i)) (b (.inl j)) = 0) ∧
    (∀ i j, i ≠ j → ω (b (.inl i)) (b (.inr j)) = 0) ∧
    ∀ i, IsUnit (ω (b (.inl i)) (b (.inr i))) := by
  simp [← toMatrix_apply, hb, Matrix.J, Matrix.one_apply]

/-- A form with Gram matrix `Matrix.J` in some basis is alternating, over any commutative
ring. -/
theorem isAlt_of_toMatrix_eq_J {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis (ι ⊕ ι) R M}
    {B : BilinForm R M} (hb : B.toMatrix b = Matrix.J ι R) : B.IsAlt := by
  rw [← Matrix.toBilin_toMatrix b B, hb, Matrix.isAlt_toBilin_iff]
  exact Matrix.isAlt_toBilin'_J ι R

/-- If a finite basis puts `B` in standard symplectic form `Matrix.J`, then `B` is
nondegenerate. -/
theorem nondegenerate_of_toMatrix_eq_J {l : Type*} [Fintype l] [DecidableEq l]
    {B : BilinForm R M} {b : Basis (l ⊕ l) R M} (hb : BilinForm.toMatrix b B = Matrix.J l R) :
    B.Nondegenerate := by
  refine (BilinForm.nondegenerate_toMatrix_iff b).mp ?_
  rw [hb]
  exact Matrix.Nondegenerate.of_det_mem_nonZeroDivisors
    (Matrix.isUnit_det_J l R).mem_nonZeroDivisors

/-- **A form with a symplectic basis is a perfect pairing**: if `B` has the standard symplectic
matrix `Matrix.J` in a finite basis, its adjoint `M → Hom(M, R)` is an isomorphism. -/
theorem isPerfPair_of_toMatrix_eq_J {l : Type*} [Fintype l] [DecidableEq l]
    {B : BilinForm R M} {b : Basis (l ⊕ l) R M} (hb : BilinForm.toMatrix b B = Matrix.J l R) :
    B.IsPerfPair := by
  refine b.isPerfPair_of_isUnit_det b B ?_
  rw [← toMatrix_eq_toMatrix₂, hb]
  exact Matrix.isUnit_det_J l R

/-- **Symplectic bases differ by a symplectic matrix.** If `B` has the standard symplectic matrix
`Matrix.J` in two bases `b` and `c`, the change of basis matrix `b.toMatrix c` is symplectic. -/
theorem basis_toMatrix_mem_symplecticGroup_of_toMatrix_eq_J {l : Type*} [Fintype l]
    [DecidableEq l] {B : BilinForm R M} {b c : Basis (l ⊕ l) R M}
    (hb : BilinForm.toMatrix b B = Matrix.J l R) (hc : BilinForm.toMatrix c B = Matrix.J l R) :
    b.toMatrix c ∈ Matrix.symplecticGroup l R := by
  have h := toMatrix_mul_basis_toMatrix b c B
  rwa [hb, hc, ← SymplecticGroup.mem_iff'] at h

/-- **Symplectic bases have unit relative determinant.** Two bases in which `B` has the standard
symplectic matrix `Matrix.J` differ by a symplectic matrix, so `b.det c = 1`. -/
theorem basis_det_eq_one_of_toMatrix_eq_J {l : Type*} [Fintype l] [DecidableEq l]
    {B : BilinForm R M} {b c : Basis (l ⊕ l) R M} (hb : BilinForm.toMatrix b B = Matrix.J l R)
    (hc : BilinForm.toMatrix c B = Matrix.J l R) : b.det c = 1 := by
  rw [Basis.det_apply,
    SymplecticGroup.det_eq_one (basis_toMatrix_mem_symplecticGroup_of_toMatrix_eq_J hb hc)]

end Determinant

section SymplecticFamily

/-! ### Symplectic families

A family `v` indexed by `κ ⊕ κ` whose Gram matrix is `Matrix.J` spans a submodule on which `B` is
the standard symplectic form. Over any commutative ring this submodule splits off orthogonally,
and adjoining `v` to a symplectic basis of its orthogonal complement gives a symplectic basis of
the whole module. -/

open Matrix

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : BilinForm R M}
  {κ : Type*} [DecidableEq κ] {v : κ ⊕ κ → M}

/-- **A symplectic family splits off orthogonally.** If the Gram matrix of a family `v` is the
standard symplectic matrix `Matrix.J`, then the span of `v` and its orthogonal complement are
complementary. No hypothesis on `B` is needed: the span carries the perfect pairing `J`. For a
single hyperbolic pair this is `LinearMap.BilinForm.IsAlt.isCompl_span_pair_orthogonal`. -/
theorem isCompl_span_range_orthogonal_of_apply_eq_J [Finite κ] (B : BilinForm R M)
    (hv : ∀ x y, B (v x) (v y) = Matrix.J κ R x y) :
    IsCompl (span R (Set.range v)) (B.orthogonal (span R (Set.range v))) := by
  have := Fintype.ofFinite κ
  -- The span of `v` is unimodular, since `J` has unit determinant, so it splits off.
  exact (isModular_restrict_span_range (one_mem _) (fun x y => by rw [one_mul, hv])
    (Matrix.isUnit_det_J κ R)).isCompl_orthogonal (one_mem _) fun _ _ => one_dvd _

/-- **Adjoining a symplectic family to a symplectic basis of its orthogonal complement gives a
symplectic basis.** Let `B` be reflexive. If the Gram matrix of `v` is `Matrix.J` and `c` is a
basis of the orthogonal complement of the span of `v` with Gram matrix `Matrix.J`, then the
vectors of `v` and of `c`, with those of `v` placed at the positions `inl (inl a)` and
`inr (inl a)`, form a basis in which the matrix of `B` is `Matrix.J`. -/
theorem IsRefl.exists_basis_toMatrix_eq_J_of_basis_orthogonal_span_range [Fintype κ]
    (hB : B.IsRefl) (hv : ∀ x y, B (v x) (v y) = Matrix.J κ R x y) {ι : Type*} [Fintype ι]
    [DecidableEq ι]
    (c : Basis (ι ⊕ ι) R (B.orthogonal (span R (Set.range v))))
    (hc : ∀ x y, B (c x) (c y) = Matrix.J ι R x y) :
    ∃ b : Basis ((κ ⊕ ι) ⊕ (κ ⊕ ι)) R M, BilinForm.toMatrix b B = Matrix.J (κ ⊕ ι) R ∧
      ⇑b = Sum.elim (Sum.elim (fun a => v (.inl a)) fun i => c (.inl i))
        (Sum.elim (fun a => v (.inr a)) fun i => c (.inr i)) := by
  set d : (κ ⊕ ι) ⊕ (κ ⊕ ι) → M := Sum.elim (Sum.elim (fun a => v (.inl a)) fun i => c (.inl i))
    (Sum.elim (fun a => v (.inr a)) fun i => c (.inr i)) with hd
  have hvc (x y) : B (v x) (c y) = 0 := mem_orthogonal_span_range_iff.1 (c y).property x
  have hcv (x y) : B (c y) (v x) = 0 := hB _ _ (hvc x y)
  have hdd (x y) : B (d x) (d y) = Matrix.J (κ ⊕ ι) R x y := by
    rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
      simp [hd, hv, hc, hvc, hcv, Matrix.J, Matrix.one_apply]
  -- Combine a basis of the span of `v` with `c` along the splitting `span v ⊕ (span v)ᗮ`.
  set b := (((Basis.span (B.linearIndependent_of_apply_eq_J hv)).prod c).map
    (prodEquivOfIsCompl _ _ (B.isCompl_span_range_orthogonal_of_apply_eq_J hv))).reindex
      (Equiv.sumSumSumComm κ κ ι ι)
  have hb : ⇑b = d := by
    ext ((x | x) | (x | x)) <;> simp [b, hd, Basis.span_apply, Equiv.sumSumSumComm]
  refine ⟨b, Matrix.ext fun x y => ?_, hb⟩
  rw [toMatrix_apply, hb, hdd]

/-- **Adjoining a hyperbolic pair to a symplectic basis of the orthogonal complement of its span
gives a symplectic basis.** The new basis puts `e` and `f` in the positions `inl 0` and `inr 0`
and shifts the given basis of the complement to the successor positions. This is the case of a
family indexed by `Unit ⊕ Unit` of
`LinearMap.BilinForm.IsRefl.exists_basis_toMatrix_eq_J_of_basis_orthogonal_span_range`. -/
theorem IsAlt.exists_basis_apply_eq_J_of_basis_orthogonal_span_pair (hB : B.IsAlt) {e f : M}
    (hfe : B f e = 1) {m : ℕ} (c : Basis (Fin m ⊕ Fin m) R (B.orthogonal (span R {e, f})))
    (hc : ∀ x y, B (c x) (c y) = Matrix.J (Fin m) R x y) :
    ∃ b : Basis (Fin (m + 1) ⊕ Fin (m + 1)) R M,
      (∀ x y, B (b x) (b y) = Matrix.J (Fin (m + 1)) R x y) ∧
        ⇑b = Sum.elim (Fin.cons e fun a => c (Sum.inl a)) (Fin.cons f fun a => c (Sum.inr a)) := by
  -- The pair is the symplectic family `w` indexed by `Unit ⊕ Unit`.
  set w : Unit ⊕ Unit → M := Sum.elim (fun _ => e) fun _ => f
  have hw (x y) : B (w x) (w y) = Matrix.J Unit R x y := by
    rcases x with _ | _ <;> rcases y with _ | _ <;>
      simp [w, Matrix.J, hB.self_eq_zero, hfe, hB.apply_eq_neg_one_of_apply_eq_one hfe]
  have hspan : span R (Set.range w) = span R {e, f} := by
    rw [Set.Sum.elim_range, Set.range_const, Set.range_const, Set.singleton_union]
  obtain ⟨b, hb, hbd⟩ := hB.isRefl.exists_basis_toMatrix_eq_J_of_basis_orthogonal_span_range hw
    (c.map (LinearEquiv.ofEq _ _ (by rw [hspan])))
    (fun x y => by simp only [Basis.map_apply, LinearEquiv.coe_ofEq_apply, hc])
  -- Reindex along `Unit ⊕ Fin m ≃ Fin (m + 1)`, sending `inl ()` to `0` and `inr a` to `a.succ`.
  set σ : Unit ⊕ Fin m ≃ Fin (m + 1) :=
    ((Equiv.sumComm _ _).trans (Equiv.optionEquivSumPUnit (Fin m)).symm).trans
      (finSuccEquiv m).symm
  refine ⟨b.reindex (σ.sumCongr σ), fun x y => ?_, ?_⟩
  · rw [← toMatrix_apply, toMatrix_reindex, hb, Matrix.reindex_sumCongr_J]
  · ext (x | x) <;> induction x using Fin.cases <;> simp [hbd, σ, w]

end SymplecticFamily

section FinrankTwo

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **An alternating form on a two-dimensional space is nondegenerate exactly when it is
nonzero.** -/
theorem IsAlt.nondegenerate_iff_ne_zero_of_finrank_eq_two {B : BilinForm K V} (hB : B.IsAlt)
    (hV : finrank K V = 2) : B.Nondegenerate ↔ B ≠ 0 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  refine ⟨Nondegenerate.ne_zero, fun hB0 => ?_⟩
  -- A hyperbolic pair `e, f` spans the plane, and pairing a kernel vector against `e` and `f`
  -- kills both of its coordinates.
  obtain ⟨w, e, hwe⟩ : ∃ w e, B w e ≠ 0 := by
    by_contra! h
    exact hB0 (LinearMap.ext₂ h)
  set f := (B w e)⁻¹ • w
  have hfe : B f e = 1 := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hwe]
  have hef : B e f = -1 := hB.apply_eq_neg_one_of_apply_eq_one hfe
  have hspan : span K {e, f} = ⊤ := by
    rw [← Matrix.range_cons_cons_empty e f ![]]
    exact (hB.linearIndependent_pair_of_apply_eq_one hfe).span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin, hV])
  refine (IsRefl.nondegenerate_iff_separatingLeft hB.isRefl).2 fun v hv => ?_
  obtain ⟨a, b, rfl⟩ := mem_span_pair.1 (hspan ▸ mem_top : v ∈ span K {e, f})
  have he := hv e
  have hf := hv f
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hfe, hef,
    hB.self_eq_zero, mul_zero, mul_one, mul_neg, zero_add, add_zero, neg_eq_zero] at he hf
  simp [he, hf]

end FinrankTwo

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {B : BilinForm K V} (hB : B.IsAlt) (hnd : B.Nondegenerate)
include hB hnd

omit [AddCommGroup V] [Module K V] [FiniteDimensional K V] hB hnd in
/-- The induction behind `IsAlt.exists_basis_toMatrix_eq_J_of_iSup_eq_top`, stated for every
space of a given dimension. -/
private theorem exists_basis_apply_eq_J_of_iSup_eq_top_aux (n : ℕ) :
    ∀ (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      finrank K V = n → ∀ (B : BilinForm K V), B.IsAlt → B.Nondegenerate →
      ∀ {ι : Type*} (W : ι → Submodule K V) (σ : ι → ι), Function.Involutive σ →
        ⨆ i, W i = ⊤ → (∀ i j, j ≠ σ i → ∀ v ∈ W i, ∀ w ∈ W j, B v w = 0) →
        ∃ (m : ℕ) (b : Basis (Fin m ⊕ Fin m) K V),
          (∀ x y, B (b x) (b y) = Matrix.J (Fin m) K x y) ∧ ∀ x, ∃ i, b x ∈ W i := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ hn B hB hnd ι W σ hσ hW horth
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨0, Basis.empty V, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  -- Choose a nonzero homogeneous vector `e` and a homogeneous partner `f` with `B f e = 1`.
  obtain ⟨i, hi⟩ : ∃ i, W i ≠ ⊥ := by
    by_contra! h
    exact bot_ne_top ((iSup_eq_bot.2 h).symm.trans hW)
  obtain ⟨e, he, he0⟩ := (Submodule.ne_bot_iff _).1 hi
  obtain ⟨w, hw, hwe⟩ := hnd.exists_mem_apply_ne_zero_of_iSup_eq_top hσ hW horth he he0
  set f := (B w e)⁻¹ • w with hf_def
  have hf : f ∈ W (σ i) := smul_mem _ _ hw
  have hfe : B f e = 1 := by rw [hf_def]; simp [inv_mul_cancel₀ hwe]
  -- Apply the induction hypothesis to the orthogonal complement of `span {e, f}`.
  set Z := B.orthogonal (span K {e, f})
  have hZn : finrank K Z + 2 = n :=
    hn ▸ hB.finrank_orthogonal_span_pair_add_two
      (hB.isUnit_apply_of_apply_eq_one hfe).ne_zero
  obtain ⟨m, c, hc, hcW⟩ := ih (finrank K Z) (by omega) Z rfl (B.restrict Z)
    (fun z => hB.self_eq_zero z) (hB.restrict_nondegenerate_orthogonal_span_pair hfe hnd)
    (fun j => (W j).comap Z.subtype) σ hσ
    (hB.iSup_comap_orthogonal_span_pair_eq_top hfe hσ hW horth he hf)
    (fun i j hij v hv w hw => horth i j hij v hv w hw)
  obtain ⟨b, hb, hbd⟩ := hB.exists_basis_apply_eq_J_of_basis_orthogonal_span_pair hfe c hc
  refine ⟨m + 1, b, hb, ?_⟩
  rintro (x | x) <;> induction x using Fin.cases
  · exact ⟨i, by simpa [hbd] using he⟩
  · obtain ⟨j, hj⟩ := hcW (Sum.inl _)
    exact ⟨j, by simpa [hbd] using hj⟩
  · exact ⟨σ i, by simpa [hbd] using hf⟩
  · obtain ⟨j, hj⟩ := hcW (Sum.inr _)
    exact ⟨j, by simpa [hbd] using hj⟩

/-- **A nondegenerate alternating form on a compatibly graded space has a homogeneous symplectic
basis.**

Let `V` be spanned by subspaces `W i`, indexed by a type with an involution `σ`, such that `B`
pairs `W i` and `W j` trivially unless `j = σ i`. Then `V` has a basis indexed by `Fin m ⊕ Fin m`
in which the matrix of `B` is the standard symplectic matrix `Matrix.J`, every vector of which
lies in one of the `W i`. -/
theorem IsAlt.exists_basis_toMatrix_eq_J_of_iSup_eq_top {ι : Type*} {W : ι → Submodule K V}
    {σ : ι → ι} (hσ : Function.Involutive σ) (hW : ⨆ i, W i = ⊤)
    (horth : ∀ i j, j ≠ σ i → ∀ v ∈ W i, ∀ w ∈ W j, B v w = 0) :
    ∃ (m : ℕ) (b : Basis (Fin m ⊕ Fin m) K V),
      BilinForm.toMatrix b B = Matrix.J (Fin m) K ∧ ∀ x, ∃ i, b x ∈ W i := by
  obtain ⟨m, b, hb, hbW⟩ := exists_basis_apply_eq_J_of_iSup_eq_top_aux (finrank K V) V rfl B hB
    hnd W σ hσ hW horth
  exact ⟨m, b, Matrix.ext fun x y => by rw [toMatrix_apply, hb], hbW⟩

/-- **A nondegenerate alternating form has a symplectic basis**: a basis indexed by
`Fin m ⊕ Fin m` in which its matrix is the standard symplectic matrix `Matrix.J`. -/
theorem IsAlt.exists_basis_toMatrix_eq_J :
    ∃ (m : ℕ) (b : Basis (Fin m ⊕ Fin m) K V), BilinForm.toMatrix b B = Matrix.J (Fin m) K := by
  obtain ⟨m, b, hb, -⟩ := hB.exists_basis_toMatrix_eq_J_of_iSup_eq_top hnd
    (W := fun _ : Unit => (⊤ : Submodule K V)) (σ := fun i => i) (fun _ => rfl) (by simp)
    (fun _ _ h => absurd (Subsingleton.elim _ _) h)
  exact ⟨m, b, hb⟩

/-- A finite-dimensional space carrying a nondegenerate alternating form has even dimension. -/
theorem IsAlt.even_finrank : Even (finrank K V) := by
  obtain ⟨m, b, -⟩ := hB.exists_basis_toMatrix_eq_J hnd
  rw [Module.finrank_eq_two_mul_card_of_basis_sum b]
  exact even_two_mul _

omit [FiniteDimensional K V] hnd in
/-- **A linear map whose kernel is the radical of an alternating form has even rank.** On a
complement of the radical the form is nondegenerate and the map restricts to an isomorphism onto
its range. No finiteness is needed: a map of infinite rank has `finrank` zero. -/
theorem IsAlt.even_finrank_range_of_ker_eq {W : Type*} [AddCommGroup W] [Module K W]
    {f : V →ₗ[K] W} (h : LinearMap.ker B = LinearMap.ker f) :
    Even (finrank K (LinearMap.range f)) := by
  by_cases hfin : Module.Finite K (LinearMap.range f)
  · obtain ⟨U, hU⟩ := (LinearMap.ker B).exists_isCompl
    let e := f.kerComplementEquivRange (h ▸ hU.symm)
    have := Module.Finite.equiv e.symm
    rw [← e.finrank_eq]
    exact (hB.restrict U).even_finrank (hB.isRefl.nondegenerate_restrict_of_isCompl_ker hU.symm)
  · rw [finrank_of_not_finite hfin]
    exact Even.zero

omit hnd in
/-- Over a field, the kernel of an alternating form has the same dimension modulo two as
the finite-dimensional ambient space. -/
theorem IsAlt.finrank_ker_mod_two : finrank K (LinearMap.ker B) % 2 = finrank K V % 2 := by
  obtain ⟨n, hn⟩ := hB.even_finrank_range_of_ker_eq (f := B) rfl
  have hsum := B.finrank_range_add_finrank_ker
  lia

/-- **Every nonzero vector heads a symplectic basis.** For a nondegenerate alternating form on a
finite-dimensional space and a nonzero vector `e`, there is a basis indexed by
`Fin (m + 1) ⊕ Fin (m + 1)` in which the matrix of the form is `Matrix.J` and whose vector at the
position `inl 0` is `e`. -/
theorem IsAlt.exists_basis_apply_eq_J_inl_zero_eq {e : V} (he : e ≠ 0) :
    ∃ (m : ℕ) (b : Basis (Fin (m + 1) ⊕ Fin (m + 1)) K V),
      (∀ x y, B (b x) (b y) = Matrix.J (Fin (m + 1)) K x y) ∧ b (Sum.inl 0) = e := by
  -- A partner `f` with `B f e = 1`.
  obtain ⟨w, hw⟩ : ∃ w, B w e ≠ 0 := by
    by_contra! h
    exact he (hnd.2 e h)
  have hfe : B ((B w e)⁻¹ • w) e = 1 := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hw]
  -- A symplectic basis of the orthogonal complement of the hyperbolic pair.
  have hZ := hB.restrict (B.orthogonal (span K {e, (B w e)⁻¹ • w}))
  obtain ⟨m, c, hc⟩ :=
    hZ.exists_basis_toMatrix_eq_J (hB.restrict_nondegenerate_orthogonal_span_pair hfe hnd)
  have hc' : ∀ x y, B (c x) (c y) = Matrix.J (Fin m) K x y := fun x y => by
    rw [← hc, toMatrix_apply, restrict_apply, LinearMap.domRestrict_apply]
  obtain ⟨b, hb, hbd⟩ := hB.exists_basis_apply_eq_J_of_basis_orthogonal_span_pair hfe c hc'
  exact ⟨m, b, hb, by rw [hbd, Sum.elim_inl, Fin.cons_zero]⟩

end LinearMap.BilinForm

namespace LinearMap

/-- **A finite-dimensional space carrying an injective alternating map into a line has even
dimension.** If `L : V → Hom(V, Q)` is injective and alternating, and `Q` is one-dimensional, then
identifying `Q` with the scalars turns `L` into a nondegenerate alternating form on `V`. This is
the dimension count for a line-valued nondegenerate form, such as the Levi form of a contact
structure. -/
theorem IsAlt.even_finrank_of_injective {K V Q : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup Q] [Module K Q] {L : V →ₗ[K] V →ₗ[K] Q}
    (hL : L.IsAlt) (hinj : Function.Injective L) (hQ : Module.finrank K Q = 1) :
    Even (Module.finrank K V) := by
  obtain ⟨e, hB⟩ := exists_nondegenerate_compr₂_of_injective hinj hQ
  exact BilinForm.IsAlt.even_finrank (fun v ↦ by simp [hL.self_eq_zero v]) hB

/-- **A skew pairing that separates the range forces even rank.** Over a field of characteristic
different from two, if `P` pairs `W` with `V`, is injective on the range of `f : V → W`, and makes
`(x, y) ↦ P (f x) y` skew-symmetric, then `f` has even rank: that form is alternating with radical
`ker f`. No finiteness is needed. -/
theorem even_finrank_range_of_skew {K V W : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (P : W →ₗ[K] V →ₗ[K] K)
    (hP : Set.InjOn P (range f)) (hskew : ∀ x y, P (f x) y = -P (f y) x) :
    Even (Module.finrank K (range f)) := by
  refine BilinForm.IsAlt.even_finrank_range_of_ker_eq (B := P.comp f) (fun x ↦ ?_) ?_
  · exact ((isUnit_iff_ne_zero.mpr (NeZero.ne (2 : K))).isSMulRegular K).eq_zero_of_eq_neg
      (hskew x x)
  · refine le_antisymm (fun x hx ↦ ?_) (ker_le_ker_comp _ _)
    exact hP (mem_range_self f x) (zero_mem _) ((mem_ker.mp hx).trans (map_zero P).symm)

end LinearMap

namespace AlternatingMap

/-- The kernel of `x ↦ f ![x, ·]`, for an alternating map `f` in two variables, consists of the `x`
with `f ![x, y] = 0` for all `y`. -/
theorem mem_ker_curryLeft_iff {R V N : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    [AddCommMonoid N] [Module R N] {f : V [⋀^Fin 2]→ₗ[R] N} {x : V} :
    x ∈ LinearMap.ker f.curryLeft ↔ ∀ y, f ![x, y] = 0 := by
  rw [LinearMap.mem_ker, AlternatingMap.ext_iff]
  simp only [curryLeft_apply_apply, zero_apply]
  refine ⟨fun h y ↦ h ![y], fun h v ↦ ?_⟩
  rw [show v = ![v 0] from funext fun i ↦ by rw [Subsingleton.elim i 0, Matrix.cons_val_zero]]
  exact h (v 0)

/-- **The rank of an alternating map in two variables is even.** No finiteness is assumed: if the
rank is infinite, the `finrank` of the range is zero. -/
theorem even_finrank_range_curryLeft {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : V [⋀^Fin 2]→ₗ[K] K) : Even (Module.finrank K (LinearMap.range f.curryLeft)) := by
  let B : LinearMap.BilinForm K V := f.toMultilinearMap.toBilinMap
  have hker : LinearMap.ker B = LinearMap.ker f.curryLeft := by
    ext x
    rw [mem_ker_curryLeft_iff, LinearMap.mem_ker, LinearMap.ext_iff]
    simp [B]
  exact LinearMap.BilinForm.IsAlt.even_finrank_range_of_ker_eq f.isAlt_toBilinMap hker

end AlternatingMap
