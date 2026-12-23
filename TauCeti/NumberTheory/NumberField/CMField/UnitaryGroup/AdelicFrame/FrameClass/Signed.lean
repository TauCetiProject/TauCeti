/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.FrameClass
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SignType
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Landherr
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SignType.Eigenbasis

/-!
# Classes of adelic frames with given signs at infinity

Let `E` be a CM field with a CM type `Φ`, and `P` a polynomial over `E` whose complex roots under
each `Φ_w` are numbered by `ι`. The classes in `TauCeti.FrameClass E ι` are those of pairs `(x, y)`,
with `x` a frame at the finite places and `y ∈ GL_n(E)`. For signs `ε_w i` at the roots,
`TauCeti.FrameClass.signedClasses Φ P ε` is the set of classes such that `y` has characteristic
polynomial `P` and is an elliptic isometry of a rational form which has the orthonormal frame `x` at
the finite places and the sign `ε_w i` on the eigenline of the `i`-th root at each infinite place
`w`.

The classes with signs `ε` and with signs `ε'` correspond to each other when the products
`ε_w i ε'_w i` have product `1` over all infinite places and roots. The correspondence multiplies
the frame `x` by some `u ∈ GL_n(𝔸_f)` which commutes with the centraliser of `y`, and does not
change `y`. In this way rational points of spaces with different signs at infinity are matched.

For a hermitian space `V` of signs `s` with an adelic frame, the signs of the class of a rational
point are read from the form of `V`. Conversely, if the signs `ε_w` are rearrangements of `s`, every
class with signs `ε` comes from a rational point of a space of signs `s`, whose component at each
infinite place is conjugate to the diagonal matrix of the roots. When `E` contains primitive fourth
and seventh roots of unity, Landherr's theorem makes all spaces of signs `s` isometric over `E`, so
such a class comes from a rational point of any given space of signs `s`.

## Main definitions

* `TauCeti.FrameClass.signedClasses Φ P ε`: the classes with characteristic polynomial `P` and
  signs `ε`.

## Main results

* `TauCeti.FrameClass.exists_perm_image_signedClasses_eq`: the change of signs on classes.
* `TauCeti.FramedHermitianSpace.frameClass_mem_signedClasses_iff`: the signs of a rational point.
* `TauCeti.FramedHermitianSpace.natCard_frameClass_mem_signedClasses`: the number of orders of the
  roots, at all infinite places, for which a rational point has the signs of the space.
* `TauCeti.FramedHermitianSpace.exists_unitaryAt_infiniteRationalEmbedding_eq_diagonal`: a pair
  with given signs is a rational point of a space, diagonal at the infinite places.
* `TauCeti.FramedHermitianSpace.exists_infiniteRationalEmbedding_eq_conj`: the archimedean component
  of a rational point with given signs is conjugate to the diagonal matrix of the roots.
* `TauCeti.FramedHermitianSpace.exists_frameClass_eq_of_mem_signedClasses`: with primitive fourth
  and seventh roots of unity in `E`, the classes with the signs of a space come from the space.

## Attribution

Adapted from `New.signedClasses` in `src/Lib/Adelic/TraceFormula/OrbitalUnfolding.lean`, and from
`New.exists_perm_signedClasses`, `New.Space.frameClass_mem_signedClasses_iff`,
`New.Space.card_mem_signedClasses` and `New.Space.exists_ratEmbed_eq_diagTorus` in
`src/Lib/Adelic/TraceFormula/TraceComparison.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean).
`exists_infiniteRationalEmbedding_eq_conj` and `exists_frameClass_eq_of_mem_signedClasses` are
steps of the proof of `New.Space.exists_classIntegral_eq` in the same file.
-/

public section

noncomputable section

open IsDedekindDomain Polynomial NumberField Matrix Equiv
open scoped NumberField.AdeleRing ComplexOrder

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

namespace FrameClass

/-- The classes of the pairs `(x, y)` such that `y` has characteristic polynomial `P` and `(y, x)`
has type `(ε, 1, {1})` (`Matrix.HasSignType`): `y` is an elliptic isometry of a rational form for
which `x` is an orthonormal frame at the finite places, and which has the signs `ε w` on the
eigenlines of the numbered roots of `P` at each infinite place `w`. -/
def signedClasses (Φ : CMType E) (P : E[X]) (ε : InfinitePlace E → ι → SignType) :
    Set (FrameClass E ι) :=
  {c | ∃ (x : GL ι 𝔸ᶠ[E]) (y : GL ι E), (y : Matrix ι ι E).charpoly = P ∧
    (y : Matrix ι ι E).HasSignType x Φ ε 1 {1} ∧ mk x y = c}

variable {Φ : CMType E} {P : E[X]} {ε : InfinitePlace E → ι → SignType}

/-- A type `(ε, 1, {1})` only depends on the class. -/
private theorem hasSignType_of_mk_eq_mk {x x' : GL ι 𝔸ᶠ[E]} {y y' : GL ι E}
    (h : mk x y = mk x' y') (hy : (y' : Matrix ι ι E).HasSignType x' Φ ε 1 {1}) :
    (y : Matrix ι ι E).HasSignType x Φ ε 1 {1} := by
  obtain ⟨z, hu, rfl⟩ := mk_eq_mk_iff.1 h
  have h' := (hasSignType_units_conj_iff z).2 hy
  rw [← Units.val_mul, ← Units.val_mul] at h'
  obtain ⟨β, h_ell, h_frame, h_pos⟩ := hasSignType_iff.1 h'
  refine hasSignType_iff.2 ⟨β, h_ell, ?_, h_pos⟩
  -- the frames `x` and `z x'` differ by an element of `G_f`
  have h_star := star_mul_mul_mul_eq_of_mem_unitaryGroupOf (Set.mem_singleton_iff.1 h_frame)
    (unitaryGroupOf_one.ge (inv_mem hu))
  have hx : GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x' *
      (x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x')⁻¹ = x := by group
  rwa [← Units.val_mul, hx] at h_star

/-- The class of `(x, y)` is in `signedClasses Φ P ε` exactly when `y` has characteristic
polynomial `P` and `(y, x)` has type `(ε, 1, {1})`. -/
@[simp]
theorem mk_mem_signedClasses_iff {x : GL ι 𝔸ᶠ[E]} {y : GL ι E} :
    mk x y ∈ signedClasses Φ P ε ↔
      (y : Matrix ι ι E).charpoly = P ∧ (y : Matrix ι ι E).HasSignType x Φ ε 1 {1} := by
  refine ⟨fun ⟨x', y', hP, hy, h⟩ ↦ ⟨?_, hasSignType_of_mk_eq_mk h.symm hy⟩,
    fun ⟨hP, hy⟩ ↦ ⟨x, y, hP, hy, rfl⟩⟩
  rw [← charpoly_mk x, ← h, charpoly_mk, hP]

/-- **Change of signs on classes.** Let `ε` and `ε'` be families of signs at the numbered roots,
such that the products `ε w i * ε' w i` have product `1`. There is a permutation `f` of the classes
that maps `signedClasses Φ P ε` onto `signedClasses Φ P ε'` for every `P`. For every
`y ∈ GL_n(E)` some `u ∈ GL_n(𝔸_f)`, which commutes with the image of every `z ∈ GL_n(E)` commuting
with `y`, satisfies `f (x, y) = (u x, y)` for all `x`, and `(y, x)` has type `(ε, 1, {1})` if and
only if `(y, u x)` has type `(ε', 1, {1})`. -/
theorem exists_perm_image_signedClasses_eq (Φ : CMType E)
    {ε ε' : InfinitePlace E → ι → SignType} (h : ∏ w, ∏ i, ε w i * ε' w i = 1) :
    ∃ f : Perm (FrameClass E ι), (∀ P, f '' signedClasses Φ P ε = signedClasses Φ P ε') ∧
      ∀ y : GL ι E, ∃ u : GL ι 𝔸ᶠ[E],
        (∀ z : GL ι E, Commute y z →
          Commute (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z) u) ∧
        (∀ x, f (mk x y) = mk (u * x) y) ∧
        ∀ x, (y : Matrix ι ι E).HasSignType x Φ ε 1 {1} ↔
          (y : Matrix ι ι E).HasSignType (u * x) Φ ε' 1 {1} := by
  have h_ne (w i) : ε' w i ≠ 0 := fun h0 ↦ by
    have h' : ∏ w, ∏ i, ε w i * ε' w i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ w)
        (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0]))
    simp [h'] at h
  have h_eq : ε' * (ε' * ε) = ε := by
    ext w i : 2
    have h0 := h_ne w i
    simp only [Pi.mul_apply]
    cases hi : ε' w i <;> simp_all
  obtain ⟨f, hf⟩ := MarkedTriple.exists_perm_hasSignType_mul_iff (n := ι)
    (X := GL ι 𝔸ᶠ[E] ⧸ finiteAdelicUnitaryGroup E ι) Φ (η := fun _ : Unit ↦ ε' * ε)
    (fun _ ↦ by simpa [mul_comm] using h)
  have h_main (y : GL ι E) : ∃ u : GL ι 𝔸ᶠ[E],
        (∀ z : GL ι E, Commute y z →
          Commute (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z) u) ∧
        (∀ x, f (mk x y) = mk (u * x) y) ∧
        ∀ x, (y : Matrix ι ι E).HasSignType x Φ ε 1 {1} ↔
          (y : Matrix ι ι E).HasSignType (u * x) Φ ε' 1 {1} := by
    obtain ⟨u, h_sign, h_comm, h_map⟩ := hf y ()
    refine ⟨u, h_comm, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [mk_def, mk_def]
      exact h_map x
    · rw [← h_sign, h_eq]
  refine ⟨f, fun P ↦ ?_, h_main⟩
  ext c
  constructor
  · rintro ⟨c, hc, rfl⟩
    induction c using FrameClass.ind with | _ x y
    obtain ⟨u, -, h_map, h_sign⟩ := h_main y
    rw [h_map, mk_mem_signedClasses_iff, ← h_sign]
    exact mk_mem_signedClasses_iff.1 hc
  · intro hc
    induction c using FrameClass.ind with | _ x y
    obtain ⟨u, -, h_map, h_sign⟩ := h_main y
    refine ⟨mk (u⁻¹ * x) y, ?_, by rw [h_map, mul_inv_cancel_left]⟩
    rw [mk_mem_signedClasses_iff, h_sign, mul_inv_cancel_left]
    exact mk_mem_signedClasses_iff.1 hc

end FrameClass

namespace FramedHermitianSpace

variable {s : ι → ℤˣ} (V : FramedHermitianSpace E s) (Φ : CMType E)

variable {V Φ} in
/-- **The signs of a rational point.** The class of a rational point `γ` of `V = (J, x)` is in
`signedClasses Φ P ε` exactly when `γ` has characteristic polynomial `P`, is an elliptic isometry
of `J`, and `J` has the signs `ε w` on the eigenlines of `γ` at every infinite place `w`: the form
`J^{Φ_w} * p_w(γ^{Φ_w})` is positive definite, for `p_w` the sign polynomial of `ε w`. -/
theorem frameClass_mem_signedClasses_iff {γ : unitaryGroupOf V.gram} {P : E[X]}
    {ε : InfinitePlace E → ι → SignType} :
    V.frameClass γ ∈ FrameClass.signedClasses Φ P ε ↔
      ((γ : GL ι E) : Matrix ι ι E).charpoly = P ∧
        ((γ : GL ι E) : Matrix ι ι E).IsEllipticSimilitude V.gram 1 ∧
        ∀ w, (V.gram.map (Φ.embedding w) *
          aeval (((γ : GL ι E) : Matrix ι ι E).map (Φ.embedding w))
            (signPolynomial (Φ.embedding w) ((γ : GL ι E) : Matrix ι ι E) (ε w))).PosDef := by
  rw [frameClass_def, FrameClass.mk_mem_signedClasses_iff, hasSignType_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨β, h_ell, h_frame, h_pos⟩ ↦ ?_,
    fun ⟨h_ell, h_pos⟩ ↦ ⟨V.gram, h_ell, V.star_mul_gram_mul_snd, h_pos⟩⟩
  -- the frame determines the form
  obtain rfl : β = V.gram := by
    have h := (Set.mem_singleton_iff.1 h_frame).trans V.star_mul_gram_mul_snd.symm
    exact Matrix.map_injective
      (FiniteAdeleRing.algebraMap_injective E (RingOfIntegers.not_isField E))
      (V.frame.2.isUnit.star.mul_right_injective (V.frame.2.isUnit.mul_left_injective h))
  exact ⟨h_ell, h_pos⟩

/-- **The number of orders of the roots.** Let the rational point `γ` of `V` be an elliptic
isometry. The families `σ` of permutations, one for each infinite place, such that the class of `γ`
has the sign `s (σ_w⁻¹ i)` at the `i`-th root at each `w`, are as many as the families of
permutations that fix the signs `s` of `V`. -/
theorem natCard_frameClass_mem_signedClasses {γ : unitaryGroupOf V.gram}
    (hγ : ((γ : GL ι E) : Matrix ι ι E).IsEllipticSimilitude V.gram 1) :
    Nat.card {σ : InfinitePlace E → Perm ι // V.frameClass γ ∈ FrameClass.signedClasses Φ
        ((γ : GL ι E) : Matrix ι ι E).charpoly
          fun w i ↦ SignType.sign (s ((σ w).symm i) : ℤ)} =
      Nat.card {σ : Perm ι // s ∘ σ = s} ^ Fintype.card (InfinitePlace E) := by
  simp only [frameClass_mem_signedClasses_iff, hγ, true_and]
  rw [Nat.card_congr (subtypePiEquivPi (β := fun _ : InfinitePlace E ↦ Perm ι)
    (p := fun {w} σ ↦ (V.gram.map (Φ.embedding w) *
      aeval (((γ : GL ι E) : Matrix ι ι E).map (Φ.embedding w))
        (signPolynomial (Φ.embedding w) ((γ : GL ι E) : Matrix ι ι E)
          fun i ↦ SignType.sign (s (σ.symm i) : ℤ))).PosDef)), Nat.card_pi]
  have h (w : InfinitePlace E) := hγ.natCard_perm_posDef_signPolynomial (Φ.embedding w) (t := s)
    (g := GeneralLinearGroup.map (Φ.infiniteAdeleToComplex w) V.frame.1)
    (V.map_star_mul_gram_mul_fst_cmType Φ w)
  simp only [h, Finset.prod_const, Finset.card_univ]

variable {Φ} in
/-- **Realisation of a type.** Suppose that `(y, x)` has type `(ε, 1, {1})` for the signs
`ε_w i = s (σ_w⁻¹ i)`, with permutations `σ_w`. Then there is a space `W` of signs `s` whose frame
has the finite component `x`, of which `y` is a rational point, and such that the component of `y`
in `U(diag s)(ℂ)` at each infinite place `w`, read through `Φ_w`, is the diagonal matrix of the
numbered roots of the characteristic polynomial of `y` in the order `σ_w`. -/
theorem exists_unitaryAt_infiniteRationalEmbedding_eq_diagonal {x : GL ι 𝔸ᶠ[E]} {y : GL ι E}
    {σ : InfinitePlace E → Perm ι} (h : (y : Matrix ι ι E).HasSignType x Φ
      (fun w i ↦ SignType.sign (s ((σ w).symm i) : ℤ)) 1 {1}) :
    ∃ (W : FramedHermitianSpace E s) (hy : y ∈ unitaryGroupOf W.gram), W.frame.2 = x ∧
      ∀ w, ((Φ.unitaryAt w s (W.infiniteRationalEmbedding ⟨y, hy⟩) : GL ι ℂ) : Matrix ι ι ℂ) =
        diagonal fun i ↦ (((y : Matrix ι ι E).charpoly.map (Φ.embedding w)).rootEnumeration ℂ
          ι (σ w i)) := by
  obtain ⟨β, h_ell, h_frame, h_pos⟩ := hasSignType_iff.1 h
  choose k hk hk' using fun w ↦
    (h_ell.posDef_signPolynomial_iff_exists_eigenbasis (Φ.embedding w) s (σ w)).1 (h_pos w)
  have h_alg (w) (A : Matrix ι ι E) : (A.map (algebraMap E (InfiniteAdeleRing E))).map
      (Φ.infiniteAdeleToComplex w) = A.map (Φ.embedding w) := by
    ext i j
    exact Φ.infiniteAdeleToComplex_algebraMap w _
  -- the eigenbases at the infinite places form a matrix over the infinite adeles
  let M (A : InfinitePlace E → Matrix ι ι ℂ) : Matrix ι ι (InfiniteAdeleRing E) :=
    of fun i j ↦ Φ.infiniteAdeleHomeomorphPi.symm fun w ↦ A w i j
  have hM (A w) : (M A).map (Φ.infiniteAdeleToComplex w) = A w := by
    ext i j
    simp [M]
  have h_inv (A B : InfinitePlace E → Matrix ι ι ℂ) (hAB : ∀ w, A w * B w = 1) : M A * M B = 1 :=
    Φ.ext_map_infiniteAdeleToComplex fun w ↦ by
      rw [Matrix.map_mul, hM, hM, hAB, Matrix.map_one _ (map_zero _) (map_one _)]
  let X : GL ι (InfiniteAdeleRing E) :=
    ⟨M fun w ↦ k w, M fun w ↦ ↑(k w)⁻¹, h_inv _ _ fun w ↦ (k w).mul_inv,
      h_inv _ _ fun w ↦ (k w).inv_mul⟩
  let W : FramedHermitianSpace E s :=
    { gram := β
      frame := (X, x)
      star_mul_gram_mul_fst := Φ.ext_map_infiniteAdeleToComplex fun w ↦ by
        rw [Matrix.map_mul, Matrix.map_mul, h_alg, star_eq_conjTranspose,
          conjTranspose_map _ (Φ.infiniteAdeleToComplex_star w), hM, hk,
          diagonal_map (map_zero _)]
        simp
      star_mul_gram_mul_snd := h_frame }
  have hy : y ∈ unitaryGroupOf W.gram := mem_unitaryGroupOf_iff.2 <| by
    simpa [star_eq_conjTranspose] using h_ell.conjTranspose_mul_mul
  refine ⟨W, hy, rfl, fun w ↦ ?_⟩
  have hX : (X : Matrix ι ι (InfiniteAdeleRing E)).map (Φ.infiniteAdeleToComplex w) = k w := hM _ w
  have hX' : (↑X⁻¹ : Matrix ι ι (InfiniteAdeleRing E)).map (Φ.infiniteAdeleToComplex w) =
      ↑(k w)⁻¹ := hM _ w
  have hW : W.frame.1 = X := rfl
  rw [CMType.coe_unitaryAt, coe_infiniteRationalEmbedding, hW]
  simp only [Units.val_mul, GeneralLinearGroup.val_map_apply, Matrix.map_mul, h_alg, hX, hX']
  rw [Matrix.mul_assoc, hk', Units.inv_mul_cancel_left]

variable {Φ} in
/-- **The archimedean component of a point with given signs.** Let the class of the rational point
`γ` of `V` be that of `(x, y)`, where `(y, x)` has the sign `s (σ_w⁻¹ i)` at the `i`-th root at each
infinite place `w`, for the CM type `Φ`. Let `t ∈ G_∞(s)` be the element whose component at each
`w`, read through `Φ_w`, is the diagonal matrix of the numbered roots of the characteristic
polynomial of `y` in the order `σ_w`. Then the archimedean component of `γ` is conjugate to `t` in
`G_∞(s)`. -/
theorem exists_infiniteRationalEmbedding_eq_conj {γ : unitaryGroupOf V.gram} {x : GL ι 𝔸ᶠ[E]}
    {y : GL ι E} (h_class : V.frameClass γ = .mk x y) {σ : InfinitePlace E → Perm ι}
    (hx : (y : Matrix ι ι E).HasSignType x Φ
      (fun w i ↦ SignType.sign (s ((σ w).symm i) : ℤ)) 1 {1})
    {t : infiniteAdelicUnitaryGroup E s}
    (ht : ∀ w, ((Φ.unitaryAt w s t : GL ι ℂ) : Matrix ι ι ℂ) = diagonal fun i ↦
      ((y : Matrix ι ι E).charpoly.map (Φ.embedding w)).rootEnumeration ℂ ι (σ w i)) :
    ∃ g : infiniteAdelicUnitaryGroup E s, V.infiniteRationalEmbedding γ = g * t * g⁻¹ := by
  obtain ⟨W, hy, rfl, hW⟩ := exists_unitaryAt_infiniteRationalEmbedding_eq_diagonal hx
  have h_class' : V.frameClass γ = W.frameClass ⟨y, hy⟩ := by rw [h_class, W.frameClass_def]
  obtain ⟨z, hz, hγ⟩ := (V.frameClass_eq_frameClass_iff W).1 h_class'
  obtain ⟨g, hg⟩ := V.exists_rationalEmbedding_eq_conj W hz
  have h_t : W.infiniteRationalEmbedding ⟨y, hy⟩ = t :=
    Φ.ext_unitaryAt fun w ↦ Subtype.ext (Units.ext ((hW w).trans (ht w).symm))
  refine ⟨adelicUnitaryGroup.infinitePart E s g, ?_⟩
  rw [← infinitePart_rationalEmbedding, hg γ ⟨y, hy⟩ hγ, map_mul, map_mul, map_inv,
    infinitePart_rationalEmbedding, h_t]

variable {Φ} in
/-- **Classes with the signs of a space come from the space.** Let `E` contain primitive fourth and
seventh roots of unity, and let `Φ` be a CM type. For a space `V` of signs `s` and permutations
`σ_w`, every class with the sign `s (σ_w⁻¹ i)` at the `i`-th root of `P` at each infinite place `w`,
read through `Φ_w`, is the class of a rational point of `V`. The class is that of a rational point
of some space of signs `s`, and by Landherr's theorem this space is isometric to `V` over `E`. -/
theorem exists_frameClass_eq_of_mem_signedClasses {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {P : E[X]} {σ : InfinitePlace E → Perm ι} {c : FrameClass E ι}
    (hc : c ∈ FrameClass.signedClasses Φ P
      fun w i ↦ SignType.sign (s ((σ w).symm i) : ℤ)) :
    ∃ γ : unitaryGroupOf V.gram, V.frameClass γ = c := by
  induction c using FrameClass.ind with | _ x y
  obtain ⟨-, hx⟩ := FrameClass.mk_mem_signedClasses_iff.1 hc
  obtain ⟨W, hy, rfl, -⟩ := exists_unitaryAt_infiniteRationalEmbedding_eq_diagonal hx
  obtain ⟨a, ha⟩ := exists_star_mul_gram_mul_eq h₄ h₇ V W
  have h_mk : FrameClass.mk W.frame.2 y = W.frameClass ⟨y, hy⟩ := by rw [frameClass_def]
  rw [h_mk]
  exact ⟨(unitaryGroupOf.frameEquiv ha).symm ⟨y, hy⟩, (V.frameClass_eq_frameClass_iff W).2
    ⟨a, ha, (unitaryGroupOf.coe_frameEquiv_symm ha _).symm⟩⟩

end FramedHermitianSpace

end TauCeti
