/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.ArbitraryBase
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients.TensorRight
public import TauCeti.AlgebraicTopology.Singular.Fibration.SerreLocalSystem.TrivialMonodromy
public import TauCeti.AlgebraicTopology.Singular.Twisted.Constant.Flat
public import TauCeti.AlgebraicTopology.Singular.Twisted.Constant.Trivialization

/-!
# The second page of the Serre spectral sequence under trivial monodromy

Let `p : E ⟶ B` be a Serre fibration and `R` a commutative ring. The second page of its Serre
spectral sequence is the homology `E²_{n,q} ≅ H_n(B; H_q(F))` of the base with coefficients in the
local system of fibre homology
(`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXIsoTwistedHomology`). When this local
system is trivial, that is, isomorphic to the constant system at a module `M`, this is homology with
constant coefficients

`E²_{n,q} ≅ H_n(B; M)`

(`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXIsoSingularHomology`). If moreover `M`
is a flat `R`-module, the universal coefficient isomorphism for flat coefficients
(`ModuleCat.singularHomologyTensorRightIso`) turns it into

`E²_{n,q} ≅ H_n(B; R) ⊗ M`

(`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXIsoTensor`), where `M` is the homology
`H_q(F; R)` of a fibre.

The hypothesis of trivial monodromy concerns the local system in the one degree `q` of the
statement, not the fundamental group of `B`: over a path-connected base, it says that `π₁(B, b)`
acts trivially on `H_q(p⁻¹(b); R)`. This holds for every `q` when `π₁(B, b)` is trivial, in
particular when `B` is simply connected, and is then found by instance search
(`Representation.isTrivial_of_subsingleton`). Over a base that is not path connected the fibres over
different path components need not have isomorphic homology, so there the hypothesis is that one
module `M` trivializes the local system over all of `B`. The flatness hypothesis is on the fibre
homology in the degree `q`; it is automatic when `R` is a field.

Neither hypothesis can be dropped for the tensor product. Over the circle, the Klein bottle has
nontrivial monodromy on the first homology of its fibre, and `E²_{1,1}` is `0` over `ℤ` while
`H₁(S¹; ℤ) ⊗ H₁(S¹; ℤ)` is `ℤ`. For the product of two real projective planes over one of them, the
monodromy is trivial but `H₁(F; ℤ) = ℤ/2` is not flat, and `E²_{2,1}` is `H₂(ℝP²; ℤ/2) = ℤ/2` while
`H₂(ℝP²; ℤ) ⊗ ℤ/2 = 0`.

These statements only concern the second page. The spectral sequence need not degenerate there: the
Hopf fibration `S³ → S²` has trivial monodromy and the same second page as the product `S² × S¹`,
but its differential `E²_{2,0} ⟶ E²_{0,1}` is an isomorphism.

## Main definitions

* `TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXIsoSingularHomology`: the isomorphism
  `E²_{n,q} ≅ H_n(B; M)` given by a trivialization of the local system of fibre homology with
  fibre `M`.
* `TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXIsoTensor`: the isomorphism
  `E²_{n,q} ≅ H_n(B; R) ⊗ M` given by a trivialization of the local system of fibre homology with
  flat fibre `M`.

## Main results

* The two isomorphisms differ by the universal coefficient isomorphism
  `ModuleCat.singularHomologyTensorRightIso`.
* `TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXIsoSingularHomology_hom_naturality`,
  `TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXIsoTensor_hom_naturality`: these
  isomorphisms are natural in maps over `B`, which act on the module `M`.
* `TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXIsoTensor_hom_naturality_of_isTrivial`
  For the homology of the fibres over `b`, they act by the map of fibres.
* `TauCeti.TopCat.nonempty_arbitraryBaseSerreSpectralSequenceSecondPageX_iso_singularHomology`: over
  every base, a trivialization with fibre `M` gives `E²_{n,q} ≅ H_n(B; M)`.
* `TauCeti.TopCat.nonempty_arbitraryBaseSerreSpectralSequenceSecondPageX_iso_tensor`: over every
  base, a trivialization with flat fibre `M` gives `E²_{n,q} ≅ H_n(B; R) ⊗ M`.
* `TauCeti.TopCat.nonempty_arbitraryBaseSerreSpectralSequenceSecondPageX_iso_tensor_of_isTrivial`:
  over a path-connected base, `E²_{n,q} ≅ H_n(B; R) ⊗ H_q(p⁻¹(b); R)` when `π₁(B, b)` acts trivially
  on the flat module `H_q(p⁻¹(b); R)`.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher, *Spectral Sequences*, Chapter 1, Theorem 1.3.
* J. McCleary, *A User's Guide to Spectral Sequences*, second edition, Cambridge University Press,
  2001, Chapter 5.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory MonoidalCategory Set Topology Topology.RelCWComplex

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{0}} {p : E ⟶ B} (R : Type) [CommRing R]

section Explicit

variable {b : sigmaCWApproximation B}
  (τ : ∀ (n : ℕ) (j : cell (univ : Set (sigmaCWApproximation B)) n),
    MoorePathBetween (sigmaCWApproximation B) b (map n j 0))

/-- **The second page of the Serre spectral sequence under trivial monodromy.** Let `p : E ⟶ B` be a
Serre fibration, and `τ` Moore paths from a point of the CW approximation `ΓB` of `B` to the centres
of the cells of `ΓB`, which exist exactly when `B` is path-connected. A trivialization `e` of the
local system of fibre homology of `p` in degree `q`, with fibre an `R`-module `M`, identifies the
object at `pq` of the second page (Mathlib's page `3`) of the Serre spectral sequence of `p`, with
`pq.2 = n - 1` and `pq.1 + pq.2 = -(q + n)`, which is the classical `E²_{n,q}`, with the singular
homology `H_n(B; M)`. For `M` one takes the homology `H_q(p⁻¹(b₀); R)` of a fibre and for `e` the
isomorphism `TauCeti.TopCat.serreFiberLocalSystemIsoConstantOfIsTrivial`. -/
def arbitraryBaseSerreSpectralSequenceSecondPageXIsoSingularHomology (hp : serreFibrations p)
    {M : ModuleCat.{0} R} (n q : ℕ)
    (e : serreFiberLocalSystem hp (ModuleCat.of R R) q ≅
      (LocalCoefficientSystem.constantFunctor B).obj M)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    ((p.arbitraryBaseSerreSpectralSequence (ModuleCat.of R R)).page 3).X pq ≅
      ((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).obj B :=
  arbitraryBaseSerreSpectralSequenceSecondPageXIsoTwistedHomology R τ hp n q pq hb ha ≪≫
    LocalCoefficientSystem.twistedHomologyIsoSingularHomology e n

/-- `TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXIsoSingularHomology` is the
identification of the second page with `H_n(B; H_q(F))`, followed by the identification
`TauCeti.LocalCoefficientSystem.twistedHomologyIsoSingularHomology` of the homology with
coefficients in the trivialized local system with singular homology. -/
theorem arbitraryBaseSerreSpectralSequenceSecondPageXIsoSingularHomology_eq (hp : serreFibrations p)
    {M : ModuleCat.{0} R} (n q : ℕ)
    (e : serreFiberLocalSystem hp (ModuleCat.of R R) q ≅
      (LocalCoefficientSystem.constantFunctor B).obj M)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    arbitraryBaseSerreSpectralSequenceSecondPageXIsoSingularHomology R τ hp n q e pq hb ha =
      arbitraryBaseSerreSpectralSequenceSecondPageXIsoTwistedHomology R τ hp n q pq hb ha ≪≫
        LocalCoefficientSystem.twistedHomologyIsoSingularHomology e n :=
  (rfl)

/-- **The second page under trivial monodromy is natural in maps over the base.** Let `f` be a map
over `B` between Serre fibrations `p` and `p'` whose local systems of fibre homology in degree `q`
are trivialized with fibres `M` and `M'`, and suppose that `f` acts on these local systems, read in
the trivializations, by a linear map `φ : M ⟶ M'`. The morphism of Serre spectral sequences induced
by `f` is then the change of coefficients along `φ` on `E²_{n,q} ≅ H_n(B; M)`. -/
@[reassoc]
theorem arbitraryBaseSerreSpectralSequenceSecondPageXIsoSingularHomology_hom_naturality
    {E' : _root_.TopCat.{0}} {p' : E' ⟶ B} {f : E ⟶ E'} (hp : serreFibrations p)
    (hp' : serreFibrations p') (hf : f ≫ p' = p) {M M' : ModuleCat.{0} R} (n q : ℕ)
    (e : serreFiberLocalSystem hp (ModuleCat.of R R) q ≅
      (LocalCoefficientSystem.constantFunctor B).obj M)
    (e' : serreFiberLocalSystem hp' (ModuleCat.of R R) q ≅
      (LocalCoefficientSystem.constantFunctor B).obj M')
    {φ : M ⟶ M'}
    (hφ : serreFiberLocalSystemMapOver hp hp' (ModuleCat.of R R) hf q ≫ e'.hom =
      e.hom ≫ (LocalCoefficientSystem.constantFunctor B).map φ)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    ((arbitraryBaseSerreSpectralSequenceMapOver (ModuleCat.of R R) hf).hom 3).f pq ≫
        (arbitraryBaseSerreSpectralSequenceSecondPageXIsoSingularHomology R τ hp' n q e' pq hb
          ha).hom =
      (arbitraryBaseSerreSpectralSequenceSecondPageXIsoSingularHomology R τ hp n q e pq hb ha).hom ≫
        ((singularHomologyFunctor (ModuleCat.{0} R) n).map φ).app B := by
  rw [arbitraryBaseSerreSpectralSequenceSecondPageXIsoSingularHomology_eq,
    arbitraryBaseSerreSpectralSequenceSecondPageXIsoSingularHomology_eq, Iso.trans_hom,
    Iso.trans_hom, Category.assoc,
    ← LocalCoefficientSystem.twistedHomologyIsoSingularHomology_hom_naturality e e' hφ]
  exact arbitraryBaseSerreSpectralSequenceSecondPageXIsoTwistedHomology_hom_naturality_assoc R τ hp
    hp' hf n q pq hb ha _

/-- **The second page of the Serre spectral sequence under trivial monodromy, as a tensor product.**
When the trivialization `e` of the local system of fibre homology in degree `q` has as fibre a flat
`R`-module `M`, the object `E²_{n,q}` of
`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXIsoSingularHomology` is identified
with `H_n(B; R) ⊗ M`. -/
def arbitraryBaseSerreSpectralSequenceSecondPageXIsoTensor (hp : serreFibrations p)
    {M : ModuleCat.{0} R} [Module.Flat R M] (n q : ℕ)
    (e : serreFiberLocalSystem hp (ModuleCat.of R R) q ≅
      (LocalCoefficientSystem.constantFunctor B).obj M)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    ((p.arbitraryBaseSerreSpectralSequence (ModuleCat.of R R)).page 3).X pq ≅
      ((singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)).obj B ⊗ M :=
  arbitraryBaseSerreSpectralSequenceSecondPageXIsoTwistedHomology R τ hp n q pq hb ha ≪≫
    LocalCoefficientSystem.twistedHomologyIsoTensor e n

/-- `TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXIsoTensor` is the identification of
the second page with `H_n(B; H_q(F))`, followed by the identification
`TauCeti.LocalCoefficientSystem.twistedHomologyIsoTensor` of the homology with coefficients in the
trivialized local system with a tensor product. -/
theorem arbitraryBaseSerreSpectralSequenceSecondPageXIsoTensor_eq (hp : serreFibrations p)
    {M : ModuleCat.{0} R} [Module.Flat R M] (n q : ℕ)
    (e : serreFiberLocalSystem hp (ModuleCat.of R R) q ≅
      (LocalCoefficientSystem.constantFunctor B).obj M)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    arbitraryBaseSerreSpectralSequenceSecondPageXIsoTensor R τ hp n q e pq hb ha =
      arbitraryBaseSerreSpectralSequenceSecondPageXIsoTwistedHomology R τ hp n q pq hb ha ≪≫
        LocalCoefficientSystem.twistedHomologyIsoTensor e n :=
  (rfl)

/-- The identification `E²_{n,q} ≅ H_n(B; R) ⊗ M`, followed by the universal coefficient isomorphism
`H_n(B; R) ⊗ M ≅ H_n(B; M)` for the flat module `M`, is the identification `E²_{n,q} ≅ H_n(B; M)`
of `TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceSecondPageXIsoSingularHomology`. -/
@[reassoc]
lemma
arbitraryBaseSerreSpectralSequenceSecondPageXIsoTensor_comp_singularHomologyTensorRightIso_hom_app
    (hp : serreFibrations p) {M : ModuleCat.{0} R} [Module.Flat R M] (n q : ℕ)
    (e : serreFiberLocalSystem hp (ModuleCat.of R R) q ≅
      (LocalCoefficientSystem.constantFunctor B).obj M)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    (arbitraryBaseSerreSpectralSequenceSecondPageXIsoTensor R τ hp n q e pq hb ha).hom ≫
        (M.singularHomologyTensorRightIso n).hom.app B =
      (arbitraryBaseSerreSpectralSequenceSecondPageXIsoSingularHomology R τ hp n q e pq hb
        ha).hom := by
  rw [arbitraryBaseSerreSpectralSequenceSecondPageXIsoTensor_eq,
    arbitraryBaseSerreSpectralSequenceSecondPageXIsoSingularHomology_eq, Iso.trans_hom,
    Iso.trans_hom, Category.assoc,
    LocalCoefficientSystem.twistedHomologyIsoTensor_hom_comp_singularHomologyTensorRightIso_hom_app]

/-- **The tensor description of the second page is natural in maps over the base.** Let `f` be a map
over `B` between Serre fibrations `p` and `p'` whose local systems of fibre homology in degree `q`
are trivialized with flat fibres `M` and `M'`, and suppose that `f` acts on these local systems,
read in the trivializations, by a linear map `φ : M ⟶ M'`. The morphism of Serre spectral sequences
induced by `f` is then `φ` on the second factor of `E²_{n,q} ≅ H_n(B; R) ⊗ M`. For the
trivializations at the homology of the fibres over a point, `φ` is the map induced by `f`
(`serreFiberLocalSystemMapOver_comp_serreFiberLocalSystemIsoConstantOfIsTrivial_hom`). -/
@[reassoc]
theorem arbitraryBaseSerreSpectralSequenceSecondPageXIsoTensor_hom_naturality
    {E' : _root_.TopCat.{0}} {p' : E' ⟶ B} {f : E ⟶ E'} (hp : serreFibrations p)
    (hp' : serreFibrations p') (hf : f ≫ p' = p) {M M' : ModuleCat.{0} R} [Module.Flat R M]
    [Module.Flat R M'] (n q : ℕ)
    (e : serreFiberLocalSystem hp (ModuleCat.of R R) q ≅
      (LocalCoefficientSystem.constantFunctor B).obj M)
    (e' : serreFiberLocalSystem hp' (ModuleCat.of R R) q ≅
      (LocalCoefficientSystem.constantFunctor B).obj M')
    {φ : M ⟶ M'}
    (hφ : serreFiberLocalSystemMapOver hp hp' (ModuleCat.of R R) hf q ≫ e'.hom =
      e.hom ≫ (LocalCoefficientSystem.constantFunctor B).map φ)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    ((arbitraryBaseSerreSpectralSequenceMapOver (ModuleCat.of R R) hf).hom 3).f pq ≫
        (arbitraryBaseSerreSpectralSequenceSecondPageXIsoTensor R τ hp' n q e' pq hb ha).hom =
      (arbitraryBaseSerreSpectralSequenceSecondPageXIsoTensor R τ hp n q e pq hb ha).hom ≫
        ((singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)).obj B ◁ φ := by
  rw [arbitraryBaseSerreSpectralSequenceSecondPageXIsoTensor_eq,
    arbitraryBaseSerreSpectralSequenceSecondPageXIsoTensor_eq, Iso.trans_hom, Iso.trans_hom,
    Category.assoc, ← LocalCoefficientSystem.twistedHomologyIsoTensor_hom_naturality e e' hφ]
  exact arbitraryBaseSerreSpectralSequenceSecondPageXIsoTwistedHomology_hom_naturality_assoc R τ hp
    hp' hf n q pq hb ha _

/-- **Under trivial monodromy, a map over the base acts on `E²_{n,q} ≅ H_n(B; R) ⊗ H_q(F; R)`
through the homology of the fibres.** For a map `f` over `B` between Serre fibrations with trivial
monodromy at `b₀` and flat fibre homology in degree `q`, the morphism of Serre spectral sequences
induced by `f` is the map `H_q(p⁻¹(b₀); R) ⟶ H_q(p'⁻¹(b₀); R)` induced by `f` on the second
factor. -/
@[reassoc]
theorem arbitraryBaseSerreSpectralSequenceSecondPageXIsoTensor_hom_naturality_of_isTrivial
    {E' : _root_.TopCat.{0}} {p' : E' ⟶ B} {f : E ⟶ E'} (hp : serreFibrations p)
    (hp' : serreFibrations p') (hf : f ≫ p' = p) [PathConnectedSpace B] (b₀ : B) (n q : ℕ)
    [(LocalCoefficientSystem.monodromyRepresentation
      (serreFiberLocalSystem hp (ModuleCat.of R R) q) b₀).IsTrivial]
    [(LocalCoefficientSystem.monodromyRepresentation
      (serreFiberLocalSystem hp' (ModuleCat.of R R) q) b₀).IsTrivial]
    [Module.Flat R (((singularHomologyFunctor (ModuleCat.{0} R) q).obj (ModuleCat.of R R)).obj
      (p.fiber b₀))]
    [Module.Flat R (((singularHomologyFunctor (ModuleCat.{0} R) q).obj (ModuleCat.of R R)).obj
      (p'.fiber b₀))]
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    ((arbitraryBaseSerreSpectralSequenceMapOver (ModuleCat.of R R) hf).hom 3).f pq ≫
        (arbitraryBaseSerreSpectralSequenceSecondPageXIsoTensor R τ hp' n q
          (serreFiberLocalSystemIsoConstantOfIsTrivial hp' (ModuleCat.of R R) q b₀) pq hb ha).hom =
      (arbitraryBaseSerreSpectralSequenceSecondPageXIsoTensor R τ hp n q
          (serreFiberLocalSystemIsoConstantOfIsTrivial hp (ModuleCat.of R R) q b₀) pq hb ha).hom ≫
        ((singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)).obj B ◁
          ((singularHomologyFunctor (ModuleCat.{0} R) q).obj (ModuleCat.of R R)).map
            (f.preimageMap hf {b₀}) :=
  arbitraryBaseSerreSpectralSequenceSecondPageXIsoTensor_hom_naturality R τ hp hp' hf n q _ _
    (serreFiberLocalSystemMapOver_comp_serreFiberLocalSystemIsoConstantOfIsTrivial_hom hp
      (ModuleCat.of R R) q b₀ hp' hf) pq hb ha

end Explicit

/-- **The second page of the Serre spectral sequence under trivial monodromy, over any base.** For a
Serre fibration `p : E ⟶ B` over a space `B`, path connected or not, whose local system of fibre
homology in degree `q` is isomorphic to the constant system at an `R`-module `M`, the object
`E²_{n,q}` of the second page is isomorphic to the singular homology `H_n(B; M)`. -/
theorem nonempty_arbitraryBaseSerreSpectralSequenceSecondPageX_iso_singularHomology
    (hp : serreFibrations p)
    {M : ModuleCat.{0} R} (n q : ℕ)
    (e : serreFiberLocalSystem hp (ModuleCat.of R R) q ≅
      (LocalCoefficientSystem.constantFunctor B).obj M)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    Nonempty (((p.arbitraryBaseSerreSpectralSequence (ModuleCat.of R R)).page 3).X pq ≅
      ((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).obj B) :=
  (nonempty_arbitraryBaseSerreSpectralSequenceSecondPageX_iso_twistedHomology R hp n q pq hb
    ha).map (· ≪≫ LocalCoefficientSystem.twistedHomologyIsoSingularHomology e n)

/-- **The second page under trivial monodromy as a tensor product, over any base.** For a Serre
fibration `p : E ⟶ B` over a space `B`, path connected or not, whose local system of fibre homology
in degree `q` is isomorphic to the constant system at a flat `R`-module `M`, the object `E²_{n,q}`
of the second page is isomorphic to `H_n(B; R) ⊗ M`. -/
theorem nonempty_arbitraryBaseSerreSpectralSequenceSecondPageX_iso_tensor (hp : serreFibrations p)
    {M : ModuleCat.{0} R} [Module.Flat R M] (n q : ℕ)
    (e : serreFiberLocalSystem hp (ModuleCat.of R R) q ≅
      (LocalCoefficientSystem.constantFunctor B).obj M)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    Nonempty (((p.arbitraryBaseSerreSpectralSequence (ModuleCat.of R R)).page 3).X pq ≅
      ((singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)).obj B ⊗ M) :=
  (nonempty_arbitraryBaseSerreSpectralSequenceSecondPageX_iso_twistedHomology R hp n q pq hb
    ha).map (· ≪≫ LocalCoefficientSystem.twistedHomologyIsoTensor e n)

/-- **`E²_{n,q} ≅ H_n(B; R) ⊗ H_q(F; R)` under trivial monodromy.** Let `p : E ⟶ B` be a Serre
fibration over a path-connected space, with fibre `F = p⁻¹(b)`. If `π₁(B, b)` acts trivially on
`H_q(F; R)` and this `R`-module is flat, then the object `E²_{n,q}` of the second page of the Serre
spectral sequence of `p` is isomorphic to `H_n(B; R) ⊗ H_q(F; R)`. Instance search finds the
hypothesis on the monodromy when `π₁(B, b)` is trivial, in particular over a simply connected base,
and flatness when `R` is a field. -/
theorem nonempty_arbitraryBaseSerreSpectralSequenceSecondPageX_iso_tensor_of_isTrivial
    (hp : serreFibrations p) [PathConnectedSpace B] (b : B) (n q : ℕ)
    [(LocalCoefficientSystem.monodromyRepresentation
      (serreFiberLocalSystem hp (ModuleCat.of R R) q) b).IsTrivial]
    [Module.Flat R (((singularHomologyFunctor (ModuleCat.{0} R) q).obj (ModuleCat.of R R)).obj
      (p.fiber b))]
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    Nonempty (((p.arbitraryBaseSerreSpectralSequence (ModuleCat.of R R)).page 3).X pq ≅
      ((singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)).obj B ⊗
        ((singularHomologyFunctor (ModuleCat.{0} R) q).obj (ModuleCat.of R R)).obj (p.fiber b)) :=
  nonempty_arbitraryBaseSerreSpectralSequenceSecondPageX_iso_tensor R hp n q
    (serreFiberLocalSystemIsoConstantOfIsTrivial hp (ModuleCat.of R R) q b) pq hb ha

end TauCeti.TopCat
