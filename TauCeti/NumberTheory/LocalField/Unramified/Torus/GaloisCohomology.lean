/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Cohomology
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Inflation
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Completion
import TauCeti.Algebra.AlgebraicGroup.Torus.GaloisCohomology
import TauCeti.NumberTheory.LocalField.Unramified.ResidueField

/-!
# The Galois cohomology of a torus over a local field is unramified

Let `E` be a nonarchimedean local field, `E^{ur}` its maximal unramified extension, and `T` a torus
over `E`, which may be ramified. The valuation ring of `E^{ur}` is a henselian discrete valuation
ring with algebraically closed residue field, so `H¹(E^{ur}, T)` is trivial. This is the case of
tori of a theorem of Steinberg, for perfect `E^{ur}`, and of Borel and Springer in general. By
inflation–restriction every class of the Galois cohomology group `H¹(E, T)` is therefore unramified,
that is, inflation

`H¹(Gal(E^{ur}/E), T(E^{ur})) → H¹(E, T)`

is an isomorphism.

## Main definitions

* `TauCeti.TorusCommHopfAlgCat.unramifiedH1MulEquivGaloisH1`: the inflation isomorphism from
  `H¹(Gal(E^{ur}/E), T(E^{ur}))` to `H¹(E, T)`.

## Main results

* `TauCeti.torusCommHopfAlgProperty.infl_unramified_bijective`: every class in `H¹(E, T)` is
  inflated from exactly one class of the maximal unramified extension.
* `TauCeti.TorusCommHopfAlgCat.map_unramifiedH1MulEquivGaloisH1`: the inflation isomorphism is
  natural in `T`.

## References

* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS 25 (1965),
  49–80, Theorem 1.9.
* A. Borel and T. A. Springer, *Rationality properties of linear algebraic groups II*, Tôhoku
  Math. J. 20 (1968), 443–497, §8.6.
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.8 and III.2.
-/

public section

open TauCeti.MaxUnramifiedCompletion ValuativeRel

namespace TauCeti

universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- **Every class in `H¹(E, T)` is unramified**, for a torus `T` over a nonarchimedean local field
`E`: the inflation map `H¹(Gal(E^{ur}/E), T(E^{ur})) → H¹(E, T)` is bijective. The torus need not
split over `E^{ur}`. -/
theorem torusCommHopfAlgProperty.infl_unramified_bijective
    {T : FiniteTypeCommHopfAlgCat.{u, u} E} (hT : torusCommHopfAlgProperty E T)
    (τ : Unramified E →ₐ[E] SeparableClosure E) :
    Function.Bijective (GaloisPoints.infl T τ) :=
  hT.infl_bijective_of_isAlgClosed_residueField 𝒪[Unramified E] τ

namespace TorusCommHopfAlgCat

variable (E) in
/-- An embedding of `E^{ur}` into the separable closure of `E`. -/
private noncomputable def unramifiedEmbedding : Unramified E →ₐ[E] SeparableClosure E :=
  have : Algebra.IsSeparable E (Unramified E) := IsGalois.to_isSeparable
  IsSepClosed.lift

variable (T : TorusCommHopfAlgCat.{u} E)

/-- **The inflation isomorphism** `H¹(Gal(E^{ur}/E), T(E^{ur})) ≃ H¹(E, T)` for a torus `T` over a
nonarchimedean local field `E`. -/
noncomputable def unramifiedH1MulEquivGaloisH1 :
    NonabelianH1 Gal(Unramified E/E) (GaloisPoints E T.obj (Unramified E)) ≃* GaloisH1 E T.obj :=
  MulEquiv.ofBijective (GaloisPoints.inflHom T.obj (unramifiedEmbedding E)) <| by
    simpa only [funext (GaloisPoints.inflHom_apply _)] using
      T.property.infl_unramified_bijective (unramifiedEmbedding E)

/-- The inflation isomorphism is the inflation map along any embedding of `E^{ur}` into the
separable closure of `E`. -/
theorem unramifiedH1MulEquivGaloisH1_apply (τ : Unramified E →ₐ[E] SeparableClosure E)
    (x : NonabelianH1 Gal(Unramified E/E) (GaloisPoints E T.obj (Unramified E))) :
    T.unramifiedH1MulEquivGaloisH1 x = GaloisPoints.infl T.obj τ x := by
  rw [GaloisPoints.infl_embedding_independent τ (unramifiedEmbedding E),
    unramifiedH1MulEquivGaloisH1, MulEquiv.ofBijective_apply, GaloisPoints.inflHom_apply]

/-- The inverse of the inflation isomorphism sends an inflated class back to its source. -/
@[simp]
theorem unramifiedH1MulEquivGaloisH1_symm_infl (τ : Unramified E →ₐ[E] SeparableClosure E)
    (x : NonabelianH1 Gal(Unramified E/E) (GaloisPoints E T.obj (Unramified E))) :
    T.unramifiedH1MulEquivGaloisH1.symm (GaloisPoints.infl T.obj τ x) = x := by
  rw [← unramifiedH1MulEquivGaloisH1_apply, MulEquiv.symm_apply_apply]

/-- **The inflation isomorphism is natural in the torus.** A homomorphism `T' → T` of tori over `E`
is given by a morphism `φ` of coordinate rings. -/
theorem map_unramifiedH1MulEquivGaloisH1 {T T' : TorusCommHopfAlgCat.{u} E}
    (φ : T.obj →ₐc[E] T'.obj)
    (x : NonabelianH1 Gal(Unramified E/E) (GaloisPoints E T'.obj (Unramified E))) :
    GaloisH1.map φ (T'.unramifiedH1MulEquivGaloisH1 x) = T.unramifiedH1MulEquivGaloisH1
      (.map (.id _) (GaloisPoints.map _ φ) (fun σ y ↦ GaloisPoints.map_smul φ σ y) x) := by
  rw [unramifiedH1MulEquivGaloisH1_apply T' (unramifiedEmbedding E),
    unramifiedH1MulEquivGaloisH1_apply T (unramifiedEmbedding E), GaloisH1.map_def,
    GaloisPoints.map_infl]

end TorusCommHopfAlgCat

end TauCeti
