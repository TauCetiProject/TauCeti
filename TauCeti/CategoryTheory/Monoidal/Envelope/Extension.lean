/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Envelope.Karoubi.Functor
public import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Lift
public import TauCeti.CategoryTheory.Preadditive.Mat.Karoubi

/-!
# Extending a monoidal functor to the additive and idempotent completion

Let `C` and `D` be monoidal preadditive categories, where `D` is idempotent complete and has finite
biproducts, and let `F : C ⥤ D` be an additive strong monoidal functor. Its extension
`CategoryTheory.Functor.envelopeExtension` to `Karoubi (Mat_ C)` is strong monoidal by the instances
for its two steps. This file proves that the isomorphism
`CategoryTheory.Functor.embeddingEnvelopeExtensionIso` between the restriction of the extension to
`C` and `F` is monoidal.

If `F` is moreover fully faithful and every object of `D` is a direct summand of a finite direct sum
of objects `F.obj X`, then the extension is an equivalence
(`CategoryTheory.Functor.FullyFaithful.isEquivalence_envelopeExtension_iff`), hence a monoidal
equivalence. So a monoidal category is recognized as the completion of a full monoidal subcategory
given by generators and relations, such as a category of diagrams.
-/

public section

open CategoryTheory Limits MonoidalCategory Idempotents

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
  [HasFiniteBiproducts D] [IsIdempotentComplete D] (F : C ⥤ D) [F.Additive]

/-- The restriction of the extension of a strong monoidal functor to `C` is `F`, as a monoidal
functor. -/
instance [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalCategory D] [MonoidalPreadditive D]
    [F.Monoidal] : NatTrans.IsMonoidal F.embeddingEnvelopeExtensionIso.hom := by
  rw [embeddingEnvelopeExtensionIso_eq, Iso.trans_hom, Iso.trans_hom, isoWhiskerLeft_hom]
  infer_instance

end CategoryTheory.Functor
